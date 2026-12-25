/**
 * The four AURORA paddle arms, drawn the way the table is drawn: the real CAD and the real joint
 * chain from lib/arm.js, under the game's own toon shading and ink outline.
 *   arms.pose(k, q)     k 0,1 the near end, 2,3 the far end; q five joint angles in radians
 *   arms.duck(k, d)     0 on the table, 1 hopped off it and out of sight
 *   arms.base(k, x, z)  stand arm k somewhere else, in the game's frame
 */
import * as THREE from '../../three/three.module.min.js';
import { loadRig } from '../../arm.js';
import { toonify, hullGeometry } from './toon.js';

/** The blade's disc, fitted to the CAD: thin axis, centre and radius read off the mesh itself. */
function discOf(geo) {
  geo.computeBoundingBox(); const b = geo.boundingBox, s = b.getSize(new THREE.Vector3()).toArray(), c = b.getCenter(new THREE.Vector3()).toArray();
  const thin = s.indexOf(Math.min(...s)), long = s.indexOf(Math.max(...s)), wide = 3 - thin - long, r = s[wide] / 2, p = geo.attributes.position;
  let sum = 0, n = 0; for (let i = 0; i < p.count; i++) if (Math.abs(p.getComponent(i, wide) - c[wide]) > r * 0.97) { sum += p.getComponent(i, long); n++; }
  c[long] = sum / n;                                               // the disc is widest at its own middle, whatever the neck adds
  const g = new THREE.CylinderGeometry(r, r, s[thin], 64); if (thin === 0) g.rotateZ(Math.PI / 2); else if (thin === 2) g.rotateX(Math.PI / 2);
  return hullGeometry(g.translate(...c));
}

export async function loadArms(url) {
  const mat = (color, name) => { const m = new THREE.MeshStandardMaterial({ color, name }); return m; };
  const body = mat(0x3a3449, 'arm'), servo = mat(0x736b8e, 'servo'), blade = mat(0xc8202b, 'rubber');
  const SERVOS = new Set(['component3_1', 'component5_1', 'component8_1', 'component9_1']);
  const rig = await loadRig(url, { materialFor: (m) => (m === 'component11_1' ? blade : SERVOS.has(m) ? servo : body) });
  rig.group.remove(rig.ball);
  rig.group.rotation.x = -Math.PI / 2;                              // z up, arms along y  ->  y up, player at +z
  toonify(rig.group, { outline: 0.0026 });
  // the rubber's pimples are in the CAD: an ink hull grown from them fills the blade with specks, so its outline is the plain disc
  let disc = null;
  rig.group.traverse((o) => { if (o.userData.hull && o.parent.name.startsWith('component11')) o.geometry = disc || (disc = discOf(o.parent.geometry)); });
  rig.group.traverse((o) => { if (o.isMesh && !o.userData.hull) { o.castShadow = true; o.receiveShadow = !o.name.startsWith('component11'); } });
  // (the blade is 5 mm thick: a shadow map that fine would only speckle it, so it takes none)
  const home = rig.arms.map((a) => a.root.position.clone()), off = [0, 0, 0, 0];
  const set = (k) => {
    const d = off[k], s = k < 2 ? -1 : 1, r = rig.arms[k].root, u = Math.min(1, d * 1.8), v = Math.max(0, (d - 0.3) / 0.7);
    r.position.copy(home[k]);
    r.position.y += s * 0.34 * u * (2 - u);                         // back off the end of the table, with a hop
    r.position.z += 0.16 * Math.sin(Math.PI * Math.min(1, d * 1.6)) - 1.5 * v * v;
    r.visible = d < 0.999;
  };
  return {
    rig, group: rig.group, joints: rig.arms.map((a) => a.joints),
    pose(k, q) { const J = rig.arms[k].joints; for (let i = 0; i < 5; i++) J[i].node.quaternion.setFromAxisAngle(J[i].axis, q[i]); },
    duck(k, d) { off[k] = d; set(k); },
    base(k, x, z) { home[k].x = x; home[k].y = -z; set(k); },
    sample: rig.sample, rallies: rig.rallies,
  };
}
