// AURORA paddle arm: the real CAD meshes, the real joint chain (from the arm's xacro/URDF) and a
// recorded doubles rally played by the trained self-play policy in MuJoCo.
//   const rig = await loadRig('assets/arm/');           // {group, arms, ball, rallies, pose(name,t), sample(name,t), events(name)}
//   rig.pose('wide', 3.2);                               // sets all four arms and the ball mesh at t seconds
// World units are metres, z up. Table top z=0.76, 1.525 x 2.74 m, net along y=0 (0.1525 m high). Ball radius 0.02 m.
import * as THREE from './three/three.module.min.js';
import { GLTFLoader } from './three/GLTFLoader.js';
import { smooth } from './claw.js';

export async function loadRig(base = 'assets/arm/', { materialFor } = {}) {
  const [meta, gltf] = await Promise.all([
    fetch(base + 'rally.json').then(r => r.json()),
    new GLTFLoader().loadAsync(base + 'paddle-arm.glb')]);
  const geo = {};
  gltf.scene.updateMatrixWorld(true);
  gltf.scene.traverse(o => { if (o.isMesh) {
    let g = o.geometry.clone(); const p = g.attributes.position, a = new Float32Array(p.count * 3), v = new THREE.Vector3();
    for (let i = 0; i < p.count; i++) { v.fromBufferAttribute(p, i).applyMatrix4(o.matrixWorld); v.toArray(a, i * 3); }
    g = new THREE.BufferGeometry().setAttribute('position', new THREE.BufferAttribute(a, 3)).setIndex(g.index);
    geo[o.name || o.parent.name] = smooth(g); } });
  const dark = new THREE.MeshStandardMaterial({ color: 0x1c1a20, roughness: .55, metalness: .1 });
  const red = new THREE.MeshStandardMaterial({ color: 0xd8321f, roughness: .7 });
  const mat = materialFor || ((mesh) => mesh === 'component11_1' ? red : dark);
  const group = new THREE.Group(), arms = [];
  const build = (b, joints) => {
    const g = new THREE.Group(); g.name = b.name; g.position.fromArray(b.pos); if (b.euler) g.rotation.set(...b.euler);
    if (b.axis) joints.push({ node: g, axis: new THREE.Vector3(...b.axis).normalize() });
    for (const m of b.meshes) { const x = new THREE.Mesh(geo[m.mesh], mat(m.mesh)); x.name = m.mesh; x.position.fromArray(m.pos); x.castShadow = true; g.add(x); }
    for (const c of b.children) g.add(build(c, joints)); return g; };
  for (const a of meta.arms) { const joints = []; const root = build(a, joints); group.add(root); arms.push({ root, joints }); }
  const ball = new THREE.Mesh(new THREE.SphereGeometry(.02, 32, 20), new THREE.MeshStandardMaterial({ color: 0xffd91f, roughness: .4 })); ball.castShadow = true; group.add(ball);

  const R = {};
  await Promise.all(Object.entries(meta.rallies).map(async ([name, r]) => {
    const q = new Int16Array(await fetch(base + r.file).then(x => x.arrayBuffer())), n = r.columns;
    // The ball turns sharply at bounces and paddle hits, between 50 Hz samples. The recorded contact points are added as knots.
    const knots = []; for (let i = 0; i < r.frames; i++) knots.push([i / r.hz, q[i * n] * r.scale, q[i * n + 1] * r.scale, q[i * n + 2] * r.scale]);
    for (const e of r.events) knots.push([e.t, ...e.pos]); knots.sort((a, b) => a[0] - b[0]); R[name] = { ...r, q, n, knots }; }));
  function sample(name, t) {
    const r = R[name]; t = Math.max(0, Math.min(r.seconds, t)); let lo = 0, hi = r.knots.length - 1;
    while (hi - lo > 1) { const m = lo + hi >> 1; r.knots[m][0] <= t ? lo = m : hi = m; }
    const A = r.knots[lo], B = r.knots[hi], u = B[0] > A[0] ? (t - A[0]) / (B[0] - A[0]) : 0, f = Math.min(r.frames - 1.0001, t * r.hz), i = f | 0, w = f - i, joints = [];
    for (let j = 3; j < 23; j++) joints.push((r.q[i * r.n + j] * (1 - w) + r.q[(i + 1) * r.n + j] * w) * r.scale);
    return { ball: [1, 2, 3].map(k => A[k] + (B[k] - A[k]) * u), joints, returns: r.counts[Math.round(f)] ?? r.returns }; }
  const pose = (name, t) => { const s = sample(name, t); ball.position.fromArray(s.ball);
    arms.forEach((a, k) => a.joints.forEach((j, m) => j.node.quaternion.setFromAxisAngle(j.axis, s.joints[k * 5 + m]))); return s; };
  return { group, arms, ball, rallies: R, sample, pose, events: n => R[n].events, geo };
}
