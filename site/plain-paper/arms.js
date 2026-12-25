// Figure 1 (the recorded rally) and Figure 8 (claw and paddle). Both use the real CAD on the real joints; any joint can be dragged within its limits.
import * as T from '../lib/three/three.module.min.js';
import { loadRig } from '../lib/arm.js';
import { loadArm } from '../lib/claw.js';
import { track, mix, ramp, smooth } from './scroll.js';
export const BASE = new URL('../assets/arm/', import.meta.url).href, RED = '#d2281c', INK = '#1b1713', V = (x = 0, y = 0, z = 0) => new T.Vector3(x, y, z);
const clamp = (x, a, b) => x < a ? a : x > b ? b : x, NAMES = ['base', 'shoulder', 'elbow', 'wrist', 'wrist roll', 'claw'], LIMIT = [1.9199, 1.6581, 1.9199, 2.3562, 2.9671];
const std = (color, roughness = .6) => new T.MeshStandardMaterial({ color, roughness, metalness: 0 });
const M = { ink: std('#28242a', .55), servo: std('#141216', .38), clay: std('#8a5a3c', .6), milk: std('#e9e4da', .6), red: std(RED, .8) };
export const mat = n => ({ base_link: M.milk, component6_1: M.clay, claw_moving_jaw: M.milk, claw_fixed_jaw: M.milk, component11_1: M.red })[n] || (/^component[13579]_1$|sts_/.test(n) ? M.servo : M.ink);

/** A figure: a transparent 3D canvas, a flat canvas for marks on top, a loop that runs only while it is seen. */
function figure(stage, { fit, view, reduced, keys = 0 }) {
  const [cv, ink] = stage.querySelectorAll('canvas'), R = new T.WebGLRenderer({ canvas: cv, antialias: true, alpha: true }); R.setClearColor(0, 0); R.shadowMap.enabled = true; R.shadowMap.type = T.PCFSoftShadowMap; R.toneMapping = T.NoToneMapping;
  const scene = new T.Scene(), cam = new T.PerspectiveCamera(14, 1, .1, 60), g = ink.getContext('2d'); cam.up.set(0, 0, 1);
  scene.add(new T.HemisphereLight('#ffffff', '#d8d2c8', 1.5)); const sun = new T.DirectionalLight('#fff', 2.3), rim = new T.DirectionalLight('#fff', .9); rim.position.set(-3, 2, 1.5); scene.add(sun, sun.target, rim);
  sun.castShadow = true; sun.shadow.mapSize.set(2048, 2048); sun.shadow.radius = 5; sun.shadow.bias = -.0004; sun.shadow.normalBias = .004;
  const F = { R, scene, cam, sun, g, w: 0, h: 0, on: false, tick: null, dirty: true, ink };
  F.size = () => { const w = stage.clientWidth, h = stage.clientHeight, d = Math.min(2, devicePixelRatio || 1); if (w === F.w && h === F.h) return; F.w = w; F.h = h; R.setPixelRatio(d); R.setSize(w, h, false); ink.width = w * d; ink.height = h * d; g.setTransform(d, 0, 0, d, 0, 0);
    // a figure that turns with the page has its views fitted here, once for each size
    F.key = Array.from({ length: keys + 1 }, (_, k) => frame(view(w, h, k / (keys || 1)), k)); F.turn(F.p); F.dirty = true; };
  // where the camera stands for one view: along its line of sight, just far enough to hold the figure, and how far off centre the figure then is
  const frame = (o, k) => { const { w, h } = F, dir = V(Math.cos(o.el) * Math.cos(o.az), Math.cos(o.el) * Math.sin(o.az), Math.sin(o.el)); cam.fov = o.fov || 14; cam.aspect = w / h; const t = Math.tan(cam.fov * Math.PI / 360); let dist = k ? F.near : 1; cam.clearViewOffset();
    // back away along the line of sight until every point of the fit list is inside
    const pts = fit(o), pad = o.pad || [0, 0, 0, 0], look = V(...o.look); for (let it = 0; it < 30; it++) { cam.position.copy(look).addScaledVector(dir, dist); cam.lookAt(look); cam.updateMatrixWorld(); cam.updateProjectionMatrix(); let x0 = 9, x1 = -9, y0 = 9, y1 = -9, bad = false; for (const p of pts) { const q = V(...p).applyMatrix4(cam.matrixWorldInverse); if (q.z > -.1) bad = true; const x = q.x / -q.z / t / cam.aspect, y = q.y / -q.z / t; x0 = Math.min(x0, x); x1 = Math.max(x1, x); y0 = Math.min(y0, y); y1 = Math.max(y1, y); }
      const r = bad ? 1.6 : Math.max((x1 - x0) / 2 / (1 - (pad[1] + pad[3]) / w), (y1 - y0) / 2 / (1 - (pad[0] + pad[2]) / h)); F.c = [(x0 + x1) / 2, (y0 + y1) / 2]; dist *= bad ? 1.6 : 1 + (r - 1) * .8; if (!bad && Math.abs(r - 1) < (k ? 1e-4 : .002)) break; }
    F.near = dist = cam.position.distanceTo(look); return { ...o, dist, x: F.c[0] * w / 2 + (pad[1] - pad[3]) / 2, y: -F.c[1] * h / 2 + (pad[2] - pad[0]) / 2 }; };
  // stand at p, 0 to 1 along those views. Between two fitted views everything is a plain mix
  F.p = 0; F.turn = p => { F.p = p = clamp(p, 0, 1); const u = p * keys, i = Math.min(Math.max(0, keys - 1), Math.floor(u)), a = F.key[i], b = F.key[i + 1] || a, m = q => mix(a[q], b[q], u - i), el = m('el'), az = m('az'); F.el = el;
    cam.position.set(...a.look).addScaledVector(V(Math.cos(el) * Math.cos(az), Math.cos(el) * Math.sin(az), Math.sin(el)), m('dist')); cam.lookAt(...a.look); cam.setViewOffset(F.w, F.h, m('x'), m('y'), F.w, F.h); cam.updateMatrixWorld(); };
  F.px = p => { const q = p.clone().project(cam); return [(q.x + 1) / 2 * F.w, (1 - q.y) / 2 * F.h, q.z]; };
  let last = 0, id = 0; const loop = now => { if (!F.on) return; id = requestAnimationFrame(loop); const dt = Math.min(.05, Math.max(0, now - last) / 1000); last = now; F.size(); g.clearRect(0, 0, F.w, F.h); if (F.tick(dt) !== false || F.dirty) { F.dirty = false; R.render(scene, cam); } };
  F.play = on => { if (on === F.on) return; F.on = on; cancelAnimationFrame(id); if (on) { last = performance.now(); id = requestAnimationFrame(loop); } }; void reduced; return F;
}

// the reading stands on clear paper: the outline of every part on screen, and the nearest place for the words that touches none of them
const outline = p => { p.sort((a, b) => a[0] - b[0] || a[1] - b[1]); const half = q => { const h = []; for (const v of q) { while (h.length > 1 && (h.at(-1)[0] - h.at(-2)[0]) * (v[1] - h.at(-2)[1]) - (h.at(-1)[1] - h.at(-2)[1]) * (v[0] - h.at(-2)[0]) <= 0) h.pop(); h.push(v); } h.pop(); return h; }; return [...half(p), ...half([...p].reverse())]; };
const touches = (x, y, a, b, H) => { let l = 1e9, r = -1e9, t = 1e9, d = -1e9; for (const p of H) { l = Math.min(l, p[0]); r = Math.max(r, p[0]); t = Math.min(t, p[1]); d = Math.max(d, p[1]); } if (l > x + a || r < x - a || t > y + b || d < y - b) return false;
  for (let i = 0; i < H.length; i++) { const p = H[i], q = H[(i + 1) % H.length], nx = q[1] - p[1], ny = p[0] - q[0]; if ((x - p[0]) * nx + (y - p[1]) * ny - Math.abs(nx) * a - Math.abs(ny) * b > 0) return false; } return true; };

/** joints: [{ node, axis, lo, hi, get(), set(v), name }] grouped in chains; the pointer turns the joint that carries what it holds. */
function handle(F, chains, meshes, on, solid = []) {
  const corners = m => { const g = m.geometry; g.boundingBox || g.computeBoundingBox(); const { min: a, max: b } = g.boundingBox; return outline([0, 1, 2, 3, 4, 5, 6, 7].map(i => F.px(V(i & 1 ? b.x : a.x, i & 2 ? b.y : a.y, i & 4 ? b.z : a.z).applyMatrix4(m.matrixWorld)))); };
  let spot = null;
  const place = (j, p, c, a, b, arc) => { const H = [...meshes.map(corners), ...solid.map(s => outline(s.map(q => F.px(V(...q)))))], free = (x, y) => x > a + 4 && x < F.w - a - 4 && y > b + 4 && y < F.h - b - 4 && !H.some(h => touches(x, y, a + 5, b + 4, h)) && !arc.some(q => Math.abs(q[0] - x) < a + 4 && Math.abs(q[1] - y) < b + 2); if (spot?.j === j && free(p[0] + spot.x, p[1] + spot.y)) return [p[0] + spot.x, p[1] + spot.y];
    const way = Math.atan2(p[1] - c[1], p[0] - c[0]); let best = null, cost = 1e9; for (let r = 12; r < 420 && r < cost; r += 8) for (let i = 0; i < 24; i++) { const t = way + i * Math.PI / 12, x = p[0] + Math.cos(t) * (r + a), y = p[1] + Math.sin(t) * (r + b), k = r + 14 * (1 - Math.cos(t - way)); if (k < cost && free(x, y)) { cost = k; best = [x, y]; } } spot = best && { j, x: best[0] - p[0], y: best[1] - p[1] }; return best; };
  const ray = new T.Raycaster(), P = new T.Vector2(), st = { hot: null, held: null, key: null };
  const owner = o => { for (let n = o; n; n = n.parent) for (const c of chains) { const i = c.joints.findIndex(j => j.node === n); if (i >= 0) return { c, i }; } for (let n = o; n; n = n.parent) for (const c of chains) if (c.root === n) return { c, i: 0 }; return null; };
  const hit = (x, y, r = 0) => { for (const [a, b] of r ? [[0, 0], [r, 0], [-r, 0], [0, r], [0, -r], [r, r], [-r, r], [r, -r], [-r, -r]] : [[0, 0]]) { P.set((x + a) / F.w * 2 - 1, 1 - (y + b) / F.h * 2); ray.setFromCamera(P, F.cam); const h = ray.intersectObjects(meshes, false)[0]; if (h) { const o = owner(h.object); if (o) return { ...o, at: h.point }; } } return null; };
  const at = e => { const r = F.ink.getBoundingClientRect(); return [e.clientX - r.left, e.clientY - r.top]; };
  F.ink.addEventListener('pointermove', e => { const [x, y] = at(e);
    if (st.held) { const j = st.held.j, dx = x - st.held.x, dy = y - st.held.y; st.held.x = x; st.held.y = y; const o = V().setFromMatrixPosition(j.node.matrixWorld), ax = j.axis.clone().transformDirection(j.node.matrixWorld), p = st.held.local.clone().applyMatrix4(j.node.matrixWorld);
      const a = F.px(p), b = F.px(p.clone().add(ax.cross(p.clone().sub(o)).multiplyScalar(.01))), jx = (b[0] - a[0]) / .01, jy = (b[1] - a[1]) / .01, n = jx * jx + jy * jy; j.set(clamp(j.get() + clamp((dx * jx + dy * jy) / (n + 900), -.2, .2), j.lo, j.hi)); on.move?.(st.held); return; }
    if (e.pointerType === 'mouse') { const h = hit(x, y, 6); st.hot = h && { c: h.c, j: h.c.joints[h.i] }; F.ink.style.cursor = h ? 'grab' : ''; } });
  F.ink.addEventListener('pointerdown', e => { const [x, y] = at(e), h = hit(x, y, e.pointerType === 'mouse' ? 6 : 14); if (!h) return; e.preventDefault(); F.ink.setPointerCapture(e.pointerId); const j = h.c.joints[h.i]; st.key = null; st.held = { c: h.c, j, x, y, local: h.at.clone().applyMatrix4(j.node.matrixWorld.clone().invert()) }; F.ink.style.cursor = 'grabbing'; on.grab?.(st.held); });
  F.ink.addEventListener('touchstart', e => { const r = F.ink.getBoundingClientRect(), t = e.touches[0]; if (hit(t.clientX - r.left, t.clientY - r.top, 14)) e.preventDefault(); }, { passive: false });
  const up = () => { if (!st.held) return; const h = st.held; st.held = null; F.ink.style.cursor = ''; on.drop?.(h); }; F.ink.addEventListener('pointerup', up); F.ink.addEventListener('pointercancel', up); F.ink.addEventListener('pointerleave', () => { if (!st.held) st.hot = null; });
  const all = chains.flatMap(c => c.joints.map(j => ({ c, j }))); let k = 1;
  F.ink.addEventListener('keydown', e => { const s = { ArrowUp: -1, ArrowDown: 1 }[e.key], d = { ArrowLeft: -1, ArrowRight: 1 }[e.key]; if (!s && !d) return; e.preventDefault(); if (s) k = (k + s + all.length) % all.length; st.key = all[k]; if (d) all[k].j.set(clamp(all[k].j.get() + d * .06, all[k].j.lo, all[k].j.hi)); on.grab?.(st.key); on.move?.(st.key); });
  F.ink.addEventListener('blur', () => { if (st.key) { on.drop?.(st.key); st.key = null; } });
  // the mark: the arc the joint has turned, and the angle
  st.draw = () => { const m = st.held || st.key || st.hot; if (!m) return; const j = m.j, g = F.g, o = V().setFromMatrixPosition(j.node.matrixWorld), ax = j.axis.clone().transformDirection(j.node.matrixWorld), v = j.get(), r = .085; if (o.lengthSq() === 0) return;
    let u = V(0, 0, 1); if (Math.abs(ax.z) > .8) u = V(0, 1, 0); u.addScaledVector(ax, -u.dot(ax)).normalize(); const w = ax.clone().cross(u), q = a => F.px(o.clone().addScaledVector(u, Math.cos(a) * r).addScaledVector(w, Math.sin(a) * r)), path = (a, b) => { g.beginPath(); for (let i = 0; i <= 40; i++) { const p = q(a + (b - a) * i / 40); i ? g.lineTo(p[0], p[1]) : g.moveTo(p[0], p[1]); } g.stroke(); };
    g.lineWidth = 1; g.strokeStyle = 'rgba(27,23,19,.35)'; path(j.lo, j.hi); if (st.held || st.key) { g.lineWidth = 2.5; g.strokeStyle = RED; path(0, v); }
    const p = q(v), c = F.px(o), t = `${j.name} ${Math.round(v * 180 / Math.PI)}°`.replace('-', '−'); g.fillStyle = RED; g.beginPath(); g.arc(p[0], p[1], 4, 0, 7); g.fill(); g.font = '600 15px Fam, sans-serif'; const a = g.measureText(t).width / 2, b = 9, s = place(j, p, c, a, b, Array.from({ length: 41 }, (_, i) => q(j.lo + (j.hi - j.lo) * i / 40))); if (!s) return;
    const ex = clamp(p[0], s[0] - a - 3, s[0] + a + 3), ey = clamp(p[1], s[1] - b - 1, s[1] + b + 1); if (Math.hypot(ex - p[0], ey - p[1]) > 16) { g.lineWidth = 1; g.strokeStyle = RED; g.beginPath(); g.moveTo(p[0], p[1]); g.lineTo(ex, ey); g.stroke(); }
    g.textAlign = 'center'; g.textBaseline = 'middle'; g.fillStyle = INK; g.fillText(t, s[0], s[1] + 1); };
  return st;
}

export async function rally(stage, { reduced, say, button }) {
  const phone = () => stage.clientWidth < 700;
  // the views, from the top of the page (p = 0) to the figure half gone (p = 1): round past the net post and up, until the whole court is seen. Once the page moves, the arms get room for their full reach and the contents beside them stay clear.
  const beside = () => Math.max(0, ...[...document.querySelectorAll('.toc a')].map(a => { const r = document.createRange(); r.selectNodeContents(a); return r.getBoundingClientRect().right; }));
  const F = figure(stage, { reduced, keys: 32, view: (w, h, p) => { const s = smooth(ramp(p, 0, .25)), side = Math.max(30, w * .05); return phone() ? { look: [0, 0, .9], az: mix(.74, -.1, p), el: mix(.38, .6, p), fov: 24, pad: [8, 10, 10, 10], s } : { look: [0, 0, .9], az: mix(.2, -.45, p), el: mix(.235, .5, p), fov: 13, pad: [6, side, 12, mix(side, Math.max(side, beside() + 18), s)], s }; },
    fit: ({ s }) => { const y = mix(1.3, 1.57, s); return [[-.7625, -1.37, .74], [.7625, -1.37, .74], [-.7625, 1.37, .74], [.7625, 1.37, .74], [.2, -y, 1.26], [.2, y, 1.26], [-.2, -y, 1.26], [-.2, y, 1.26]]; } });
  const rig = await loadRig(BASE, { materialFor: mat }), { scene, sun } = F; scene.add(rig.group);
  // the table: top 2.74 x 1.525 m, net 15.25 cm, lying on the page
  const blue = std('#1d56a8', .75), white = new T.MeshStandardMaterial({ color: '#fff', roughness: .8 }), add = (geo, m, x, y, z) => { const o = new T.Mesh(geo, m); o.position.set(x, y, z); o.receiveShadow = true; scene.add(o); return o; }, box = (a, b, c) => new T.BoxGeometry(a, b, c);
  add(box(1.525, 2.74, .03), blue, 0, 0, .745).castShadow = true; for (const s of [-1, 1]) { add(box(.02, 2.74, .001), white, s * .7525, 0, .7605); add(box(1.525, .02, .001), white, 0, s * 1.36, .7605); } add(box(.003, 2.74, .001), white, 0, 0, .7605);
  const net = document.createElement('canvas'); net.width = 1024; net.height = 96; const n = net.getContext('2d'); n.strokeStyle = 'rgba(20,18,22,.85)'; n.lineWidth = 1.3; for (let x = 0; x <= 1024; x += 8) { n.beginPath(); n.moveTo(x, 0); n.lineTo(x, 96); n.stroke(); } for (let y = 0; y <= 96; y += 8) { n.beginPath(); n.moveTo(0, y); n.lineTo(1024, y); n.stroke(); } n.fillStyle = '#fff'; n.fillRect(0, 0, 1024, 9);
  const tx = new T.CanvasTexture(net); tx.anisotropy = 8; tx.colorSpace = T.SRGBColorSpace; const nm = new T.Mesh(new T.PlaneGeometry(1.83, .1525), new T.MeshBasicMaterial({ map: tx, transparent: true, side: T.DoubleSide, depthWrite: false })); nm.rotation.x = Math.PI / 2; nm.position.set(0, 0, .76 + .07625); scene.add(nm);
  // the tape has a thickness, so the net is still a line when it is seen from its end
  add(box(1.83, .004, .0143), new T.MeshBasicMaterial({ color: '#fff' }), 0, 0, .90535);
  for (const s of [-1, 1]) add(new T.CylinderGeometry(.006, .006, .19, 12), M.servo, s * .915, 0, .83).rotation.x = Math.PI / 2;
  const sheet = add(new T.PlaneGeometry(9, 9), new T.ShadowMaterial({ color: '#3a3026', opacity: .2 }), 0, 0, .729); sheet.receiveShadow = true;
  sun.position.set(1.1, -.7, 4); sun.target.position.set(0, 0, .76); Object.assign(sun.shadow.camera, { left: -2, right: 2, top: 2, bottom: -2, near: 1, far: 7 });
  rig.ball.material = std('#ff7a1a', .5); rig.ball.scale.setScalar(1.15);
  const NAME = 'wide', end = rig.rallies[NAME].seconds, ev = rig.events(NAME), hits = ev.filter(e => e.type.startsWith('blade')), off = rig.arms.map(() => [0, 0, 0, 0, 0]), cur = rig.arms.map(() => [0, 0, 0, 0, 0]);
  const chains = rig.arms.map((a, k) => ({ root: a.root, joints: a.joints.map((j, i) => ({ node: j.node, axis: j.axis, lo: -LIMIT[i], hi: LIMIT[i], name: NAMES[i], get: () => cur[k][i], set: v => { off[k][i] = v - (cur[k][i] - off[k][i]); cur[k][i] = v; j.node.quaternion.setFromAxisAngle(j.axis, v); } })) }));
  const meshes = []; rig.arms.forEach(a => a.root.traverse(o => { if (o.isMesh) { o.receiveShadow = true; meshes.push(o); } }));
  let t = 2.62, held = 0, playing = !reduced, wait = 0, shown = '';
  const top = [[-.7625, -1.37, .745], [.7625, -1.37, .745], [-.7625, 1.37, .745], [.7625, 1.37, .745], [-.7625, -1.37, .76], [.7625, -1.37, .76], [-.7625, 1.37, .76], [.7625, 1.37, .76]], mesh = [[-.915, 0, .73], [.915, 0, .73], [-.915, 0, .925], [.915, 0, .925]];
  const H = handle(F, chains, meshes, { grab() { held = 1; wait = 1.1; }, drop() { held = 0; wait = 1.1; } }, [top, mesh]);
  button.textContent = playing ? 'Pause' : 'Play'; button.addEventListener('click', () => { playing = !playing; button.textContent = playing ? 'Pause' : 'Play'; });
  // the camera follows the page, from the moment the page leaves its top and the whole figure is in sight. It waits while a joint is held, then catches up. Both the camera and the rally start from the still picture, once that is gone.
  const from = [0, 0], top0 = () => { const r = stage.getBoundingClientRect(), H = innerHeight; from[0] = Math.max(.1, Math.min((r.top + scrollY) / H, 1 - r.height / H)); }; let goal = 0, behind = 0, still = .4; top0(); addEventListener('resize', top0);
  track(stage, p => { goal = p; }, { from, to: [0, .5], rest: 0 });
  // a longer reading may take another line, in the space under the caption: the page below never moves
  const cap = say.closest('figcaption');
  F.tick = dt => { if (still > 0 && stage.dataset.state === 'ready') still -= dt; if (H.held || still > 0) behind = F.p - goal; else behind = Math.abs(behind) < .001 ? 0 : behind * Math.exp(-dt * 6); if (F.p !== goal + behind) F.turn(goal + behind);
    const loose = off.some(o => o.some(v => Math.abs(v) > .002)); if (!held && wait > 0) wait -= dt; const run = playing && !held && wait <= 0 && still <= 0;
    if (!held && wait <= 0 && loose) off.forEach(o => o.forEach((v, i) => o[i] = v * Math.exp(-dt * 6)));
    if (run && !(loose && off.some(o => o.some(v => Math.abs(v) > .15)))) { t += dt; if (t > end + .5) t = 0; }
    const s = rig.pose(NAME, Math.min(t, end)); rig.arms.forEach((a, k) => a.joints.forEach((j, i) => { const v = clamp(s.joints[k * 5 + i] + off[k][i], -LIMIT[i], LIMIT[i]); cur[k][i] = v; j.node.quaternion.setFromAxisAngle(j.axis, v); })); scene.updateMatrixWorld();
    H.draw(); const c = hits.filter(e => e.t <= t).length, m = held || wait > 0 && loose ? 'The rally waits while you hold a joint.' : `Return ${Math.max(0, c - 1)} of 18. ${F.ink.matches(':focus-visible') ? 'Arrow keys choose and turn a joint.' : 'Drag any joint.'}`; if (m !== shown) { cap.style.height = m.endsWith('Drag any joint.') ? '' : cap.style.height || cap.getBoundingClientRect().height + 'px'; say.textContent = shown = m; } };
  F.size(); return { play: F.play, F, set t(v) { t = v; playing = false; }, H, chains, rig };
}

// Figure 8 follows the page. Every joint has its own times and angles: 0 the folded arms come in at the bottom of the window, 1 the figure stands in the middle, 2 it is gone at the top.
// Folded flat, up into the pose of the still picture, then the claw closes and lifts, and the paddle draws back and plays a stroke.
const PATH = [
  [[[0, .1], [.8, -.2], [1.2, -.2], [1.9, .1]], [[0, 1.35], [.8, .5], [1.35, .5], [1.9, .75]], [[0, -1.25], [.88, .5]], [[0, -2.3], [.94, 1.35], [1.35, 1.35], [1.9, 1.6]], [[.3, 0], [.96, .3]], [[0, 0], [.4, 0], [.96, .85], [1.06, .85], [1.4, .1]]],
  [[[0, -.1], [.8, .15], [1.04, .15], [1.17, -.2], [1.42, .05]], [[0, 1.35], [.8, .6], [1.04, .6], [1.17, 1], [1.42, .1], [1.9, 0]], [[0, -1.25], [.88, .75], [1.04, .75], [1.17, .3], [1.42, .5], [1.9, .9]], [[0, -2.05], [.94, .55], [1.04, .55], [1.17, -.05], [1.42, .2]], [[1.04, 0], [1.17, .4], [1.42, -.4]]]];
// on a phone the stroke ends nearer, so that the paddle and its shadow stay on the paper
const NEAR = PATH.map((p, k) => k ? [p[0], [...p[1].slice(0, 4), [1.42, .35]], [...p[2].slice(0, 4), [1.42, .62], [1.9, .7]], [...p[3].slice(0, 4), [1.42, .35]], p[4]] : p);
// its files are fetched in a quiet moment, so that the arms are built and folded before the page reaches them
if (!navigator.connection?.saveData) (window.requestIdleCallback || setTimeout)(() => ['pair.glb', 'pair.json', 'claw/claw.urdf'].forEach(f => fetch(BASE + f, { priority: 'low' }).catch(() => {})), { timeout: 4000 });
const turn = (keys, q) => { const i = keys.findIndex(k => k[0] >= q); if (i < 1) return keys.at(i)[1]; const [a, b] = [keys[i - 1], keys[i]]; return mix(a[1], b[1], smooth(ramp(q, a[0], b[0]))); };
// do two arms touch? every part by its box: two boxes are apart if some direction shows a gap between them
const boxes = ms => ms.map(m => { const { min: a, max: b } = m.geometry.boundingBox || (m.geometry.computeBoundingBox(), m.geometry.boundingBox), e = m.matrixWorld.elements; return { p: [0, 1, 2, 3, 4, 5, 6, 7].map(i => V(i & 1 ? b.x : a.x, i & 2 ? b.y : a.y, i & 4 ? b.z : a.z).applyMatrix4(m.matrixWorld)), n: [0, 4, 8].map(i => V(e[i], e[i + 1], e[i + 2])) }; });
const gap = (A, B, n) => { let a0 = 1e9, a1 = -1e9, b0 = 1e9, b1 = -1e9; for (const p of A.p) { const d = p.dot(n); a0 = Math.min(a0, d); a1 = Math.max(a1, d); } for (const p of B.p) { const d = p.dot(n); b0 = Math.min(b0, d); b1 = Math.max(b1, d); } return a1 < b0 || b1 < a0; };
const meet = (a, b) => { const B = boxes(b); return boxes(a).some(p => B.some(q => ![...p.n, ...q.n, ...p.n.flatMap(u => q.n.map(v => u.clone().cross(v))).filter(n => n.lengthSq() > 1e-6)].some(n => gap(p, q, n)))); };

export async function hands(stage, { say }) {
  const phone = matchMedia('(max-width:700px)').matches, path = phone ? NEAR : PATH; // the same width at which the still changes
  const F = figure(stage, { view: (w, h) => phone ? { look: [0, 0, .25], az: -1.15, el: .3, fov: 16, pad: [w > 500 ? 32 : 16, 14, 20, 14] } : { look: [0, 0, .25], az: -1.2, el: .22, fov: 13, pad: [14, 30, 34, 30] }, fit: () => phone ? [[-.42, 0, 0], [.42, 0, 0], [-.3, 0, .52], [.6, 0, .46]] : [[-.62, 0, 0], [.62, 0, 0], [-.3, 0, .56], [.84, 0, .4], [.4, 0, .58]] });
  const { scene, sun } = F, X = phone ? .28 : .46, POSE = path.map(p => p.map(keys => turn(keys, 1)));
  const made = await Promise.all(['claw', 'paddle'].map(async (kind, k) => { const arm = await loadArm(BASE, { materialFor: mat }), hand = arm.hands[kind], g = new T.Group(); g.position.set(k ? X * .55 : -X, 0, 0); g.add(arm.root); arm.wrist.add(hand.root); hand.root.matrixAutoUpdate = true; scene.add(g);
    const js = [arm.joints.base_yaw, arm.joints.shoulder, arm.joints.elbow, hand.joints.wrist_pitch, hand.joints.wrist_roll, ...(kind === 'claw' ? [hand.joints.gripper] : [])], set = (i, v) => { const j = js[i]; j.value = clamp(v, j.lower, j.upper); j.node.quaternion.setFromAxisAngle(j.axis, j.value); };
    POSE[k].forEach((v, i) => js[i] && set(i, v)); return { root: g, joints: js.map((j, i) => ({ node: j.node, axis: j.axis, lo: j.lower, hi: j.upper, name: NAMES[i], get: () => j.value, set: v => set(i, v) })) }; }));
  const meshes = []; scene.traverse(o => { if (o.isMesh) { o.castShadow = o.receiveShadow = true; meshes.push(o); } });
  const sheet = new T.Mesh(new T.PlaneGeometry(6, 6), new T.ShadowMaterial({ color: '#3a3026', opacity: .22 })); sheet.receiveShadow = true; scene.add(sheet); sun.position.set(-.8, -1.4, 3); Object.assign(sun.shadow.camera, { left: -1, right: 1, top: 1, bottom: -1, near: .5, far: 5 });
  // the page moves an arm until someone takes hold of it; from then on it is theirs, and the page has it back once the figure has left the window, or at once if they let go without turning anything
  const parts = made.map(c => meshes.filter(m => { for (let n = m; n; n = n.parent) if (n === c.root) return true; })), touch = () => { scene.updateMatrixWorld(); return meet(parts[0], parts[1]); };
  const mine = [false, false], had = ['', ''], last = made.map(c => c.joints.map(j => j.get())), at = [1, 1], pose = (k, q) => path[k].forEach((keys, i) => made[k].joints[i].set(turn(keys, q))), now = k => made[k].joints.map(j => j.get()).join();
  const box = stage.getBoundingClientRect(), below = box.top + box.height / 2 > innerHeight / 2, away = () => { const r = stage.getBoundingClientRect(); return r.bottom <= 0 || r.top >= innerHeight; };
  let come = below ? 0 : 1, go = come, wait = !away(), shown = '';
  // a hand cannot push an arm into the ground or into the other arm: the joint stays where it last stood clear
  const upper = made.map(c => { const a = []; c.joints[1].node.traverse(o => o.isMesh && a.push(o)); return a; }), low = k => { scene.updateMatrixWorld(); return Math.min(...boxes(upper[k]).flatMap(b => b.p.map(p => p.z))); };
  const block = m => { const k = made.indexOf(m.c), v = m.j.get(), z = low(k), hit = touch(); if (z >= 0 && !hit) return; m.j.set(last[k][m.c.joints.indexOf(m.j)]); if (!(z < 0 && low(k) > z || hit && !touch())) m.j.set(v); };
  const H = handle(F, made, meshes, { grab(m) { const k = made.indexOf(m.c); if (!mine[k]) { mine[k] = true; had[k] = last[k].join(); } },
    drop() { mine.forEach((_, k) => { if (now(k) === had[k]) mine[k] = false; }); }, move(m) { block(m); const v = m.j.get(), stop = v <= m.j.lo + .01 || v >= m.j.hi - .01; say.textContent = stop ? `That is as far as the ${m.j.name} goes.` : ''; } });
  track(stage, p => { come = p; }, { from: [1, .55], to: [.5, .5] }); track(stage, p => { go = p; }, { from: [.5, .5], to: [0, .8], rest: 0 });
  F.tick = dt => { const q = come + go; if (wait && (below ? q >= 1 : q <= 1)) wait = false; if (!wait) made.forEach((c, k) => { const was = at[k]; if (mine[k] || was === q) return; const clear = mine[1 - k] && was !== null && !touch();
      pose(k, at[k] = was === null ? q : was + clamp(q - was, -dt * 6, dt * 6)); if (clear && touch()) pose(k, at[k] = was); if (H.hot?.c === c) H.hot = null; }); scene.updateMatrixWorld(); H.draw(); last.forEach((a, k) => made[k].joints.forEach((j, i) => a[i] = j.get())); const all = now(0) + now(1), same = all === shown; shown = all; return !same; }; F.size();
  // built out of sight, the live arms take the still's place before anyone looks; built in sight, they stand as in the still until the page brings the figure to the middle
  if (!wait) { made.forEach((_, k) => pose(k, at[k] = come + go)); scene.updateMatrixWorld(); F.R.render(scene, F.cam); const still = stage.querySelector('.still'); still.style.transition = 'none'; still.style.visibility = 'hidden'; }
  const play = on => { F.dirty = true; if (away()) { wait = false; made.forEach((c, k) => { if ((H.held || H.key)?.c !== c) { mine[k] = false; at[k] = null; } }); say.textContent = ''; } F.play(on); };
  return { play, F, H, made, pose, touch };
}
