// Build-time conversion of the game's own procedural geometry, not a replacement model.
import * as THREE from 'three';
import { writeFileSync, readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { fileURLToPath } from 'node:url';
import table from './assets/table.js';
import net from './assets/net.js';
import paddle from './assets/paddle.js';
import ball from './assets/ball.js';

const revision = '741d1decda66e4f9d667f0522d840df6bb939f22';
const factories = { table, net, paddle, ball };
const spacing = { table: .025, net: .009, paddle: .0031, ball: .0013 };
const precision = 10000;
const pack = v => Math.round(v * precision);
const vector = new THREE.Vector3();
const a = new THREE.Vector3(), b = new THREE.Vector3(), c = new THREE.Vector3();
const colors = [], models = {}, hashes = {};
function colorIndex(hex) {
  const value = '#' + hex;
  if (!colors.includes(value)) colors.push(value);
  return colors.indexOf(value);
}
function vertices(mesh) {
  const geometry = mesh.geometry, p = geometry.getAttribute('position');
  const index = geometry.index;
  const result = [];
  for (let i = 0; i < (index?.count ?? p.count); i += 3) {
    const ids = [i, i + 1, i + 2].map(j => index ? index.getX(j) : j);
    a.fromBufferAttribute(p, ids[0]).applyMatrix4(mesh.matrixWorld);
    b.fromBufferAttribute(p, ids[1]).applyMatrix4(mesh.matrixWorld);
    c.fromBufferAttribute(p, ids[2]).applyMatrix4(mesh.matrixWorld);
    const normal = b.clone().sub(a).cross(c.clone().sub(a));
    const area = normal.length() / 2;
    if (area < 1e-12) continue;
    result.push({ triangle: [a.clone(), b.clone(), c.clone()], normal: normal.normalize(), area,
      color: colorIndex(mesh.material.color.getHexString()) });
  }
  return result;
}
for (const [name, factory] of Object.entries(factories)) {
  const group = factory(THREE);
  group.updateMatrixWorld(true);
  const triangles = [];
  const points = [], positions = [], indices = [], vertexIds = new Map();
  const bound = new THREE.Box3().setFromObject(group);
  const originY = name === 'paddle' ? group.userData.blade.centerY : name === 'ball' ? group.userData.ball.radius : 0;
  group.traverse(mesh => {
    if (!mesh.isMesh) return;
    // The game's cloth is a transparent grid. Sample its original rows/columns;
    // do not turn its underlying PlaneGeometry into an opaque sheet.
    if (mesh === group.userData.cloth) {
      const p = mesh.geometry.getAttribute('position');
      for (let i = 0; i < p.count; i++) {
        vector.fromBufferAttribute(p, i).applyMatrix4(mesh.matrixWorld);
        points.push(pack(vector.x), pack(vector.y - originY), pack(vector.z), 0, 0, 0,
          colorIndex(mesh.material.color.getHexString()));
      }
      return;
    }
    triangles.push(...vertices(mesh));
  });
  const samples = new Set();
  for (const t of triangles) {
    const ids = t.triangle.map(p => {
      const vertex = [pack(p.x), pack(p.y - originY), pack(p.z)];
      const key = vertex.join(',');
      if (!vertexIds.has(key)) {
        vertexIds.set(key, positions.length / 3);
        positions.push(...vertex);
      }
      return vertexIds.get(key);
    });
    indices.push(...ids);
    // Fitted rubber covers the plywood and sponge caps. Keep their actual
    // sidewalls and all depth geometry, but avoid shipping dots on buried caps.
    if(name==='paddle'&&Math.abs(t.normal.z)>.9) {
      const color=colors[t.color],z=t.triangle[0].z;
      if(color==='#8c1f26'||color==='#30303f'||
        (color==='#eed2a4'&&Math.abs(z)<.005)||
        (color==='#c8202b'&&t.normal.z<0)||
        (color==='#1a1a1f'&&t.normal.z>0))continue;
    }
    // Project each original face onto its dominant coordinate plane, and
    // intersect a shared Cartesian lattice with the triangle. Coplanar faces
    // share the same grid instead of revealing their triangulation as swirls.
    const normal = t.normal.toArray();
    const drop = normal.map(Math.abs).indexOf(Math.max(...normal.map(Math.abs)));
    const axes = [0, 1, 2].filter(i => i !== drop);
    const face = t.triangle.map(p => p.toArray());
    const [ax,ay] = axes;
    const minX = Math.ceil(Math.min(...face.map(p => p[ax])) / spacing[name]);
    const maxX = Math.floor(Math.max(...face.map(p => p[ax])) / spacing[name]);
    const minY = Math.ceil(Math.min(...face.map(p => p[ay])) / spacing[name]);
    const maxY = Math.floor(Math.max(...face.map(p => p[ay])) / spacing[name]);
    const [p0,p1,p2] = face;
    const denominator = (p1[ay]-p2[ay])*(p0[ax]-p2[ax])+(p2[ax]-p1[ax])*(p0[ay]-p2[ay]);
    for (let j=minY;j<=maxY;j++) for (let i=minX;i<=maxX;i++) {
      const x=i*spacing[name],y=j*spacing[name];
      const u=((p1[ay]-p2[ay])*(x-p2[ax])+(p2[ax]-p1[ax])*(y-p2[ay]))/denominator;
      const v=((p2[ay]-p0[ay])*(x-p2[ax])+(p0[ax]-p2[ax])*(y-p2[ay]))/denominator;
      const w=1-u-v;
      if(Math.min(u,v,w)<-1e-7)continue;
      vector.copy(t.triangle[0]).multiplyScalar(u).addScaledVector(t.triangle[1],v).addScaledVector(t.triangle[2],w);
      const sample=[pack(vector.x),pack(vector.y-originY),pack(vector.z),...normal.map(pack),t.color];
      const key=sample.join(',');
      if(samples.has(key))continue;
      samples.add(key);points.push(...sample);
    }
  }
  const bounds = [bound.min.toArray(), bound.max.toArray()];
  const size = bound.getSize(new THREE.Vector3()).toArray();
  if (name === 'table' && (Math.abs(size[0] - 1.525) > .002 || Math.abs(size[2] - 2.74) > .002)) throw new Error('Table proportions changed');
  if (name === 'paddle' && (Math.abs(size[0] - .1524) > .002 || Math.abs(size[1] - .2455) > .003)) throw new Error('Paddle silhouette changed');
  if (!points.every(Number.isFinite)) throw new Error('Invalid surface sample');
  models[name] = { points, positions, indices, bounds, originY };
  hashes[name + '.js'] = createHash('sha256').update(readFileSync(new URL('./assets/' + name + '.js', import.meta.url))).digest('hex');
  console.log(`${name}: ${points.length / 7} dots, ${positions.length / 3} vertices, ${indices.length / 3} triangles; ${size.map(v => v.toFixed(4)).join(' × ')} m`);
}
const data = { precision, colors, models };
const destination = new URL('../../pongping-mesh-data.js', import.meta.url);
writeFileSync(destination, '/* Generated from JENW1N/celluloid at ' + revision + '. Run tools/pongping/sample.mjs to rebuild. */\nwindow.PongPingMeshData=' + JSON.stringify(data) + ';\n');
writeFileSync(new URL('./provenance.json', import.meta.url), JSON.stringify({ repository: 'https://github.com/JENW1N/celluloid', revision, three: THREE.REVISION, sha256: hashes, palette: 'Original asset material colours; the portfolio applies its own display palettes.' }, null, 2) + '\n');
console.log('Wrote ' + fileURLToPath(destination));
