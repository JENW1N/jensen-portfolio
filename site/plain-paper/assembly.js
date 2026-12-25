// Figure 7: the claw arm in its fifteen printed parts and servos, the real CAD, laid out along their own axes as in the engineering drawing. The scroll puts it together.
import * as T from '../lib/three/three.module.min.js';
import { loadArm } from '../lib/claw.js';
import { mat, BASE } from './arms.js';
import { track, clamp, mix, ramp, smooth } from './scroll.js';
const V = (x, y, z) => new T.Vector3(x, y, z);
// where each part waits, in millimetres from its place, and in what order it comes home: from the base out to the claw
const AWAY = [[-70, 0, 0], [-30, 0, 62], [0, 0, 88], [0, -120, 100], [0, 0, 150], [0, -120, 178], [70, 0, 178], [100, -120, 178], [150, 0, 178], [205, 0, 178], [205, -95, 178], [262, 0, 178], [262, 100, 178], [330, -10, 178], [330, 62, 178]];
export async function assembly(stage) {
  const cv = stage.querySelector('canvas'), arm = await loadArm(BASE, { materialFor: mat }), hand = arm.hands.claw, whole = new T.Group(); arm.wrist.add(hand.root); hand.root.matrixAutoUpdate = true; whole.add(arm.root); whole.updateMatrixWorld(true);
  const R = new T.WebGLRenderer({ canvas: cv, antialias: true, alpha: true }); R.setClearColor(0, 0); R.shadowMap.enabled = true; R.shadowMap.type = T.PCFSoftShadowMap; R.toneMapping = T.NoToneMapping;
  const scene = new T.Scene(), cam = new T.OrthographicCamera(-1, 1, 1, -1, .1, 10); cam.up.set(0, 0, 1); scene.add(new T.HemisphereLight('#ffffff', '#d8d2c8', 1.5)); const sun = new T.DirectionalLight('#fff', 2.3), rim = new T.DirectionalLight('#fff', .9); rim.position.set(3, 2, 1.5); scene.add(sun, sun.target, rim);
  sun.position.set(.75, -1.15, 3); sun.target.position.set(.3, 0, .1); sun.castShadow = true; sun.shadow.mapSize.set(2048, 2048); sun.shadow.radius = 5; sun.shadow.bias = -.0004; sun.shadow.normalBias = .003; Object.assign(sun.shadow.camera, { left: -.9, right: .9, top: .9, bottom: -.9, near: .5, far: 5 });
  const sheet = new T.Mesh(new T.PlaneGeometry(5, 5), new T.ShadowMaterial({ color: '#3a3026', opacity: .2 })); sheet.receiveShadow = true; scene.add(sheet);
  // the heavy work is done in pieces, with a frame for the page between them
  const breathe = () => new Promise(r => requestAnimationFrame(() => setTimeout(r)));
  await breathe(); const src = []; whole.traverse(o => o.isMesh && src.push(o)); const parts = src.map((o, i) => { const m = new T.Mesh(o.geometry, o.material); o.matrixWorld.decompose(m.position, m.quaternion, m.scale); m.castShadow = m.receiveShadow = true; scene.add(m); const box = new T.Box3().setFromObject(m); return { m, home: m.position.clone(), away: V(...(AWAY[i] || [0, 0, 0])).multiplyScalar(.001), mid: box.getCenter(V()), box, i }; });
  // the thin lines of the drawing: from where a part is to where it goes
  const lines = new T.LineSegments(new T.BufferGeometry().setAttribute('position', new T.BufferAttribute(new Float32Array(parts.length * 6), 3)), new T.LineBasicMaterial({ color: '#a39b90', transparent: true })); lines.frustumCulled = false; scene.add(lines);
  const dir = V(.62, -1, .62).normalize(), n = parts.length; let p = 1, on = false, frame = 0, drawn = false, W = 0, H = 0, fit = null;
  const move = q => { const a = lines.geometry.attributes.position; let far = 0; for (const o of parts) { const t = 1 - smooth(ramp(q, .06 + o.i / n * .5, .4 + o.i / n * .5)); o.m.position.copy(o.home).addScaledVector(o.away, t); far = Math.max(far, t); a.setXYZ(o.i * 2, o.mid.x, o.mid.y, o.mid.z); a.setXYZ(o.i * 2 + 1, o.mid.x + o.away.x * t, o.mid.y + o.away.y * t, o.mid.z + o.away.z * t); } a.needsUpdate = true; lines.visible = far > .001; lines.material.opacity = Math.min(1, far * 1.5); };
  // the view that holds every part, for the parts laid out and for the arm put together
  const view = t => { cam.position.set(0, 0, 0).add(dir); cam.lookAt(0, 0, 0); cam.updateMatrixWorld(); let x0 = 9, x1 = -9, y0 = 9, y1 = -9; for (const o of parts) for (let k = 0; k < 8; k++) { const v = V(k & 1 ? o.box.max.x : o.box.min.x, k & 2 ? o.box.max.y : o.box.min.y, k & 4 ? o.box.max.z : o.box.min.z).addScaledVector(o.away, t).applyMatrix4(cam.matrixWorldInverse); x0 = Math.min(x0, v.x); x1 = Math.max(x1, v.x); y0 = Math.min(y0, v.y); y1 = Math.max(y1, v.y); } return [(x0 + x1) / 2, (y0 + y1) / 2, Math.max((y1 - y0) / 2, (x1 - x0) / 2 * H / W) * 1.1]; };
  function draw() { const w = stage.clientWidth, h = stage.clientHeight; if (!w) return; if (w !== W || h !== H) { W = w; H = h; R.setPixelRatio(Math.min(devicePixelRatio || 1, 2)); R.setSize(w, h, false); fit = [view(1), view(0)]; }
    move(p); const k = smooth(ramp(p, .3, 1)), [x, y, u] = fit[0].map((v, i) => mix(v, fit[1][i], k)); cam.position.copy(dir).multiplyScalar(3); cam.lookAt(0, 0, 0); cam.left = x - u * w / h; cam.right = x + u * w / h; cam.top = y + u; cam.bottom = y - u; cam.updateProjectionMatrix(); R.render(scene, cam); drawn = true; }
  await breathe(); await R.compileAsync(scene, cam); await breathe();
  const ask = () => { if (on && !frame) frame = requestAnimationFrame(() => { frame = 0; if (on) draw(); }); };
  track(stage, q => { p = q; ask(); }, { from: [.88, .4], to: [.42, .5] }); new ResizeObserver(ask).observe(stage); cv.addEventListener('webglcontextrestored', ask); draw(); void clamp;
  return { drawn: () => drawn, play(v) { on = v; if (v) ask(); } };
}
