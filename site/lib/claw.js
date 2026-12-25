// AURORA with the claw on, from its own URDF (assets/arm/claw/claw.urdf), and the paddle hand that goes on the same wrist.
//   const claw = await loadClaw('assets/arm/');            // { root, links, joints, set(name, radians), pose({name: radians}), home() }
//   const arm  = await loadArm('assets/arm/');             // one arm, two loose hands: { root, joints, hands: { claw, paddle }, wrist, geo }
// Units are metres and radians, z up, exactly as in the URDF. joints[name] = { node, axis, lower, upper, value }.
// Shapes come from pair.glb (the same parts as claw/meshes/*.stl, a third of the size). Pass { stl: true } to read the STL files instead.
import * as THREE from './three/three.module.min.js';
import { GLTFLoader } from './three/GLTFLoader.js';

const nums = s => s.trim().split(/\s+/).map(Number), ONE = new THREE.Vector3(1, 1, 1);
const originOf = e => { const o = e.querySelector(':scope > origin'), [x, y, z] = nums(o?.getAttribute('xyz') || '0 0 0'), [r, p, w] = nums(o?.getAttribute('rpy') || '0 0 0');
  return new THREE.Matrix4().compose(new THREE.Vector3(x, y, z), new THREE.Quaternion().setFromEuler(new THREE.Euler(r, p, w, 'ZYX')), ONE); };

/** URDF text -> { root, links: Map(name -> [{mesh, matrix}]), joints: [{name, type, parent, child, matrix, axis, lower, upper}] } */
export function parseURDF(text) {
  const doc = new DOMParser().parseFromString(text, 'text/xml'); if (doc.querySelector('parsererror')) throw Error('URDF does not parse');
  const links = new Map(), kids = new Set(), joints = [];
  for (const l of doc.querySelectorAll('robot > link')) links.set(l.getAttribute('name'), [...l.querySelectorAll(':scope > visual')].map(v => ({ mesh: v.querySelector('mesh').getAttribute('filename').split('/').pop().replace(/\.\w+$/, ''), matrix: originOf(v) })));
  for (const j of doc.querySelectorAll('robot > joint')) { const g = t => j.querySelector(`:scope > ${t}`), child = g('child').getAttribute('link'); kids.add(child);
    joints.push({ name: j.getAttribute('name'), type: j.getAttribute('type'), parent: g('parent').getAttribute('link'), child, matrix: originOf(j), axis: new THREE.Vector3(...nums(g('axis')?.getAttribute('xyz') || '1 0 0')).normalize(), lower: +(g('limit')?.getAttribute('lower') ?? -Infinity), upper: +(g('limit')?.getAttribute('upper') ?? Infinity) }); }
  return { root: [...links.keys()].find(n => !kids.has(n)), links, joints };
}
const place = (o, m) => { m.decompose(o.position, o.quaternion, o.scale); return o; };
/** Each joint is two nodes: `seat` stands at the joint's origin, `node` inside it turns. */
function build(desc, geo, mat, from = desc.root) {
  const links = {}, joints = {}, meshes = [];
  const grow = (name, holder) => { links[name] = holder; holder.name = name;
    for (const v of desc.links.get(name) || []) { const m = place(new THREE.Mesh(geo[v.mesh], mat(v.mesh, name)), v.matrix); m.name = v.mesh; m.userData.link = name; holder.add(m); meshes.push(m); }
    for (const j of desc.joints) if (j.parent === name) { const seat = place(new THREE.Group(), j.matrix), node = new THREE.Group(); seat.add(node); holder.add(seat); if (j.type !== 'fixed') joints[j.name] = { ...j, seat, node, value: 0 }; else j.seat = seat; grow(j.child, node); }
    return holder; };
  const root = grow(from, new THREE.Group());
  const set = (name, v) => { const j = joints[name]; j.value = Math.max(j.lower, Math.min(j.upper, v)); j.node.quaternion.setFromAxisAngle(j.axis, j.value); return j.value; };
  return { root, links, joints, meshes, set, pose(o) { for (const k in o) set(k, o[k]); }, home() { for (const k in joints) set(k, 0); } };
}
// The normals toCreasedNormals(g, .6) gives: each face takes the mean of the faces in its own 1 cm cell that lean less than .6 radians from it. Faces of one cell with one
// direction share an answer, so it is worked out once for all of them. In metres a cell holds thousands of faces, and one by one that held the page up for seconds.
export function smooth(g) {
  if (g.index) g = g.toNonIndexed(); const p = g.attributes.position.array, N = p.length / 9, out = new Float32Array(p.length), cells = new Map(), mine = new Array(N * 3), near = Math.cos(.6), k100 = (1 + 1e-10) * 1e2, at = v => ~~(v * k100) + 1024, step = v => Math.round(v * 8192) + 8192;
  for (let i = 0; i < N; i++) { const o = i * 9, ux = p[o + 6] - p[o + 3], uy = p[o + 7] - p[o + 4], uz = p[o + 8] - p[o + 5], vx = p[o] - p[o + 3], vy = p[o + 1] - p[o + 4], vz = p[o + 2] - p[o + 5], a = uy * vz - uz * vy, b = uz * vx - ux * vz, c = ux * vy - uy * vx, l = Math.hypot(a, b, c) || 1, x = a / l, y = b / l, z = c / l, way = (step(x) * 16400 + step(y)) * 16400 + step(z);
    for (let n = 0; n < 3; n++) { const q = o + n * 3, id = (at(p[q]) * 2048 + at(p[q + 1])) * 2048 + at(p[q + 2]); let cell = cells.get(id); if (!cell) cells.set(id, cell = new Map()); let d = cell.get(way); if (!d) cell.set(way, d = { x, y, z, n: 0 }); d.n++; mine[i * 3 + n] = d; } }
  for (const cell of cells.values()) { const all = [...cell.values()]; for (const d of all) { let x = 0, y = 0, z = 0; for (const e of all) if (d.x * e.x + d.y * e.y + d.z * e.z > near) { x += e.x * e.n; y += e.y * e.n; z += e.z * e.n; } const l = Math.hypot(x, y, z) || 1; d.to = [x / l, y / l, z / l]; } }
  mine.forEach((d, i) => out.set(d.to, i * 3)); return g.setAttribute('normal', new THREE.BufferAttribute(out, 3));
}
// one set of shapes for every arm on the page
const kept = {}, shapes = base => kept[base] ||= read(base).catch(e => { delete kept[base]; throw e; });
async function read(base) {
  const g = await new GLTFLoader().loadAsync(base + 'pair.glb'), geo = {}, v = new THREE.Vector3(); g.scene.updateMatrixWorld(true);
  // one shape at a time, and the page gets its turn whenever this has taken 8 ms
  const all = []; g.scene.traverse(o => o.isMesh && all.push(o)); let t = performance.now();
  for (const o of all) { if (performance.now() - t > 8) { await new Promise(r => setTimeout(r)); t = performance.now(); } const p = o.geometry.attributes.position, a = new Float32Array(p.count * 3); for (let i = 0; i < p.count; i++) v.fromBufferAttribute(p, i).applyMatrix4(o.matrixWorld).toArray(a, i * 3);
    geo[o.name || o.parent.name] = smooth(new THREE.BufferGeometry().setAttribute('position', new THREE.BufferAttribute(a, 3)).setIndex(o.geometry.index)); }
  return geo;
}
async function stls(base, names) {
  const geo = {}; await Promise.all(names.map(async n => { const d = new DataView(await fetch(`${base}claw/meshes/${n}.stl`).then(r => r.arrayBuffer())), k = d.getUint32(80, true), a = new Float32Array(k * 9);
    for (let i = 0; i < k; i++) for (let j = 0; j < 9; j++) a[i * 9 + j] = d.getFloat32(96 + i * 50 + j * 4, true); geo[n] = smooth(new THREE.BufferGeometry().setAttribute('position', new THREE.BufferAttribute(a, 3))); })); return geo;
}
const plain = (() => { let m; return () => m ||= new THREE.MeshStandardMaterial({ color: 0x2a2233, roughness: .55 }); })();
const text = u => fetch(u).then(r => { if (!r.ok) throw Error(u + ' ' + r.status); return r.text(); });

export async function loadClaw(base = 'assets/arm/', { materialFor = plain, stl = false } = {}) {
  const desc = parseURDF(await text(base + 'claw/claw.urdf')), names = [...new Set([...desc.links.values()].flat().map(v => v.mesh))];
  return build(desc, stl ? await stls(base, names) : await shapes(base), materialFor);
}

/** The arm up to its wrist, with the claw and the paddle as two separate hands. hand.root stands at the wrist joint's origin. */
export async function loadArm(base = 'assets/arm/', { materialFor = plain, split } = {}) {
  const [urdf, pair, geo] = await Promise.all([text(base + 'claw/claw.urdf'), fetch(base + 'pair.json').then(r => r.json()), shapes(base)]);
  split?.(geo); const all = parseURDF(urdf), wj = all.joints.find(j => j.name === 'wrist_pitch');
  const m4 = r => new THREE.Matrix4().set(...r.flat()), NAME = { 'Revolute 16': 'wrist_pitch', 'Revolute 18': 'wrist_roll' };
  // the paddle's chain, in the same form as the URDF's
  const pad = { links: new Map(), joints: [] };
  for (const j of pair.rig.joints) if (/^component(8|9|10|11)_1$/.test(j.child)) { const lim = all.joints.find(k => k.name === NAME[j.name]);
    pad.joints.push({ name: NAME[j.name] || j.name, type: j.type === 'fixed' ? 'fixed' : 'revolute', parent: j.parent, child: j.child, matrix: m4(j.origin), axis: new THREE.Vector3(...j.axis).normalize(), lower: lim?.lower, upper: lim?.upper }); }
  for (const p of pair.paddle) pad.links.set(p.link, [{ mesh: pair.geometries[p.geometry].name, matrix: m4(p.local) }]);
  // a hand on its own: a bare link holding just the wrist joint
  const hand = (desc, first) => { const only = { links: desc.links, joints: [{ ...first, parent: 'wrist' }, ...desc.joints.filter(j => j !== first && j.parent !== 'component7_1')] }; const h = build(only, geo, materialFor, 'wrist'); return h; };
  const arm = build({ ...all, joints: all.joints.filter(j => j !== wj) }, geo, materialFor);
  return { ...arm, geo, wrist: arm.links.component7_1, hands: { claw: hand(all, wj), paddle: hand(pad, pad.joints.find(j => j.name === 'wrist_pitch')) } };
}
