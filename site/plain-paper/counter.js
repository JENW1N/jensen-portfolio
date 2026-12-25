// Figure 11: Ohmlet's breadboard on the page. The scroll takes one circuit off it and puts the 0-9 counter on, wires it, and turns the board until the digit faces you.
// The board, the parts, the wire routes and the solver are Ohmlet's own (assets/ohm-1). Where everything stands is a pure function of the scroll; only the electricity runs in time.
import * as T from '../lib/three/three.module.min.js';
import * as O from '../assets/ohm-1/ohmlet.js';
import { read, COUNT, RED, BLK, YEL, ORG, GRN } from '../assets/ohm-1/circuits.js';
import { track, clamp, mix, ramp, smooth } from './scroll.js';

const V = (x = 0, y = 0, z = 0) => new T.Vector3(x, y, z), RAD = Math.PI / 180, FIRST = 'blink a red light', NINE = 'count to nine';
// the story, in parts of the way: the first circuit leaves, the counter arrives and is wired, it counts, the board turns
const OUT = [.09, .36], IN = [.31, .63], LIVE = .64, TURN = [.67, .97];
const story = q => ({ a: 1 - ramp(q, ...OUT), n: ramp(q, ...IN), k: smooth(ramp(q, ...TURN)) });
const ISO = { yaw: -45, el: 35.264 }, FACE = { yaw: 0, el: 64 }, BOTTOM = -1.2;
const STEP = 2.5e-4;             // seconds for each step of the solver: the digits change at the same times as with a fifth of it

// ---------------------------------------------------------------- the circuits, on a half-size board
// Ohmlet's layouts are for the long board; these stand on its half board, the same holes some columns to the left.
const PSU = { x: 10.6, z: -9.2 }, PLUS = 'top+11', MINUS = 'top-12', LEADS = [{ id: 'P1', from: PLUS, to: 'PS1:+', color: RED }, { id: 'P2', from: MINUS, to: 'PS1:-', color: BLK }];
const half = (L, cols, rails) => { const h = s => s.replace(/^([a-j])(\d+)$/, (_, r, n) => r + (n - cols)).replace(/^(top|bot)([+-])(\d+)$/, (_, r, s, n) => r + s + (n - rails));
  return { ...L, board: 'half', components: L.components.map(c => c.type === 'power_supply' ? { ...c, pos: PSU } : { ...c, ...c.at && { at: h(c.at) }, ...c.holes && { holes: c.holes.map(h) } }), wires: [...L.wires.filter(w => !/^P/.test(w.id)).map(w => ({ ...w, from: h(w.from), to: h(w.to) })), ...LEADS] }; };
// Ohmlet's own counter example, part for part, less the reset button, which nothing here would press. Its wiring crosses the digit, so it is laid out again: both chips stand the other way round and the ground comes from below, and nothing passes in front of the number.
const counterLayout = () => { const L = COUNT(), part = (id, more) => ({ ...L.components.find(c => c.id === id), ...more }), W = (from, to, color, i) => ({ id: 'n' + i, from, to, color });
  return { version: 1, board: 'half', components: [part('PS1', { pos: PSU }), part('U1', { at: 'f5', rotation: 180 }), part('U2', { at: 'f12', rotation: 180 }), part('DS1', { at: 'f24' }), ...Object.entries({ R1: ['h7', 'h8'], R2: ['i6', 'i7'], C1: ['j6', 'bot-4'], R3: ['j18', 'bot-10'], RA: ['g13', 'g20'], RB: ['h15', 'h21'], RC: ['g16', 'h27'], RD: ['j12', 'j25'], RE: ['i14', 'i24'], RF: ['d14', 'd25'], RG: ['c13', 'c24'] }).map(([id, holes]) => part(id, { holes }))],
    wires: [['top+0', 'bot+0', RED], ['top-1', 'bot-1', BLK], ['a5', 'top+3', RED], ['a8', 'top-5', BLK], ['d7', 'g6', YEL], ['b6', 'b19', ORG], ['j8', 'bot+5', RED], ['a12', 'top-9', BLK], ['a17', 'top+13', RED], ['a18', 'top-14', BLK], ['j19', 'bot+15', RED], ['f20', 'e20', GRN], ['f21', 'e21', GRN], ['b20', 'b27', GRN], ['a21', 'a28', GRN], ['j26', 'bot-20', BLK]].map((w, i) => W(...w, i)).concat(LEADS) }; };
const place = R => R.name === 'count' ? counterLayout() : R.name === 'night' ? half(R.layout, 0, 0) : half(R.layout, 12, 10);

// ---------------------------------------------------------------- one plain material for each of Ohmlet's: no reflections to compute, few shaders to compile
const INK = '#28242a', plain = new WeakMap(), PAINT = { [RED]: '#d2281c', [BLK]: INK };
const std = (color, roughness = .6, more) => new T.MeshStandardMaterial({ color, roughness, metalness: 0, ...more });
const flat = m => { if (!m.isMeshStandardMaterial) return m; let q = plain.get(m); if (!q) { const metal = m.metalness > .5; q = std(metal ? '#c6c8cc' : m.color, metal ? .42 : clamp(m.roughness, .34, .9), { map: m.map, vertexColors: m.vertexColors, transparent: m.transparent, opacity: m.opacity, depthWrite: m.depthWrite, side: m.side }); plain.set(m, q); } return q; };
const dress = (o, live) => o.traverse(m => { if (!m.isMesh) return; if (!live?.(m)) m.material = Array.isArray(m.material) ? m.material.map(flat) : flat(m.material); m.castShadow = !m.material.transparent; m.receiveShadow = true; });
const wires = {}, paint = c => wires[c] ||= std(PAINT[c] || c, .42), tipMat = std('#c6c8cc', .4), tipGeo = new T.CylinderGeometry(.075, .06, 1, 10).translate(0, .5, 0), capGeo = new T.SphereGeometry(.17, 12, 8);

const LOOK = { red: '#ff2a1a', green: '#1fc05a', blue: '#2d6bff', yellow: '#ffb400', white: '#fff1cf' };       // what each light looks like when it is lit

// a jumper that can be part of the way from one hole to the other
function jumper(path, color, bare = [1, 1]) {
  const N = 110, g = new T.Group(), tube = new T.Mesh(new T.TubeGeometry(path, N, .17, 9), paint(color)), at = path.getSpacedPoints(N), cap = new T.Mesh(capGeo, paint(color)), tips = [0, 1].map(i => { const m = new T.Mesh(tipGeo, tipMat), p = at[i * N]; m.position.set(p.x, -.16, p.z); m.visible = false; g.add(m); return m; }), H = at[0].y + .18, n = tube.geometry.index.count / N;
  g.add(tube, cap); g.traverse(m => { if (m.isMesh) m.castShadow = m.receiveShadow = true; }); let was = -1;
  return { g, set(f) { if (f === was) return; was = f; g.visible = f > 0; if (!g.visible) return; const a = clamp(f / .06), b = clamp((f - .06) / .88) * N, c = clamp((f - .94) / .06), i = Math.floor(b);
    tips[0].visible = !!bare[0]; tips[0].scale.y = H * Math.max(.01, a); tips[1].visible = c > 0 && !!bare[1]; tips[1].scale.y = H * Math.max(.01, c); tips[1].position.y = -.16 + H * (1 - c);
    tube.visible = b > 0; tube.geometry.setDrawRange(0, i * n); cap.visible = a >= 1 && f < 1; if (cap.visible) cap.position.copy(at[i]).lerp(at[Math.min(N, i + 1)], b - i); } };
}

// ---------------------------------------------------------------- one circuit: its parts with their seats in the board, its wires, its solver
const right = V(Math.cos(ISO.yaw * RAD), 0, -Math.sin(ISO.yaw * RAD)), HOVER = 4.6, pause = () => new Promise(r => setTimeout(r));
let planning = Promise.resolve();
async function circuit(text, fan) {       // fan: the way out of the picture for the leftmost part and for the rightmost, in degrees from the right, so that no two ways cross
  const R = read(text), L = place(R), cfg = O.boardConfigOf(L), hole = r => { const q = O.holePosition(O.parseHole(r)); return V(q.x, 0, q.z); };
  O.planRoutes(L); const pose = new Map(L.components.map(c => [c.id, O.routedComponentPose(c.id)])), paths = L.wires.filter(w => !/^P/.test(w.id)).map(w => { const geo = O.wireGeometry(hole(w.from), hole(w.to), .17, w.id), path = geo.parameters.path; geo.dispose(); return [path, w.color, hole(w.from)]; }); // the planner remembers one layout, so all of it is read before anything else runs
  await pause(); const g = new T.Group(), C = { name: R.name, text, color: R.color, g, parts: [], wires: [], u: -1, on: false, glow: 0, sig: '', t: 0, light: null };
  for (const c of L.components) { if (c.type === 'power_supply') continue; const e = O.getEntry(c.type), pins = O.componentPinHoles(c, e, cfg).map(q => { const p = O.holePosition(q); return V(p.x, 0, p.z); }), b = O.buildComponentObject(c, e, pins, pose.get(c.id) || undefined), out = c.type === 'led' || c.type === 'seven_segment'; let glass = null;
    b.object.traverse(m => { if (m.isMesh && m.material.transmission > 0) glass = m.material; }); if (glass) { glass.transmission = 0; glass.clearcoat = 0; glass.transparent = true; glass.opacity = .86; glass.roughness = .3; C.glass = glass; C.cold = glass.color.clone().multiplyScalar(R.color === 'white' || R.color === 'blue' ? .95 : .72); glass.color.copy(C.cold); C.hot = new T.Color(LOOK[R.color]); } // clear glass would draw the whole picture twice
    dress(b.object, m => out && m.material.emissive?.getHex() || m.material === glass); b.object.traverse(m => { if (m.material === glass) m.castShadow = true; if (m.isSprite) m.scale.set(0, 0, 0); });
    if (c.type === 'seven_segment') b.object.traverse(m => { if (m.isMesh && m.material.transparent && !m.material.map) m.visible = false; }); // its dark window dulls the segments
    b.object.updateMatrixWorld(true); const box = new T.Box3().setFromObject(b.object), at = box.getCenter(V()); at.y = 0; const pv = new T.Group(); b.object.position.sub(at); pv.add(b.object); pv.visible = false; g.add(pv); const P = { c, e, b, pv, at, x: at.dot(right) }; C.parts.push(P); if (out) C.out = P; if (g.children.length % 4 === 0) await pause(); }
  // everything comes from the right, so the left goes in first and comes out last: nothing passes over a part that is standing
  C.parts.sort((a, b) => a.x - b.x); const n = C.parts.length;
  C.parts.forEach((p, i) => { const f = n > 1 ? i / (n - 1) : .5, th = mix(...fan, f) * RAD; p.t0 = f * .3; p.t1 = p.t0 + .34; p.way = right.clone().multiplyScalar(Math.cos(th) * 46).add(V(0, Math.sin(th) * 46, 0)); p.tip = -.5; });
  paths.sort((a, b) => a[2].x - b[2].x); paths.forEach(([path, color], i) => { const w = jumper(path, color), m = paths.length; w.t0 = .62 + (m > 1 ? i / (m - 1) : 0) * .2; w.t1 = w.t0 + .18; g.add(w.g); C.wires.push(w); });
  C.engine = new O.SimEngine(L);
  // u = 0: nothing of it is here. u = 1: every part is in its holes and every wire is in place. The way back is the same way.
  C.set = u => { if (u === C.u) return false; C.u = u; g.visible = u > 0; if (!g.visible) return true;
    for (const p of C.parts) { const v = ramp(u, p.t0, p.t1), far = (1 - Math.min(1, v / .74)) ** 2; p.pv.visible = v > 0; if (!p.pv.visible) continue; p.pv.position.copy(p.at).addScaledVector(p.way, far); p.pv.position.y += HOVER * (1 - smooth(ramp(v, .52, 1))); p.pv.setRotationFromAxisAngle(AXIS, p.tip * Math.min(1, far * 3)); }
    for (const w of C.wires) w.set(smooth(ramp(u, w.t0, w.t1))); return true; };
  C.set(0); return C;
}
const AXIS = V(Math.sin(ISO.yaw * RAD), 0, Math.cos(ISO.yaw * RAD));
const make = (text, ...fan) => planning = planning.catch(() => {}).then(() => circuit(text, fan)), UP = [74, 54];

// ---------------------------------------------------------------- the figure
export async function counter(stage, { reduced }) {
  const cv = document.createElement('canvas'); cv.setAttribute('role', 'img'); stage.append(cv); const small = innerWidth < 700;
  const R = new T.WebGLRenderer({ canvas: cv, antialias: true, alpha: true }); R.setClearColor(0, 0); R.toneMapping = T.NoToneMapping; R.shadowMap.enabled = true; R.shadowMap.type = T.PCFSoftShadowMap; R.shadowMap.autoUpdate = false; R.info.autoReset = true;
  const scene = new T.Scene(), cam = new T.OrthographicCamera(-1, 1, 1, -1, 1, 300), sky = new T.HemisphereLight('#ffffff', '#cfc8bd', 1.55), sun = new T.DirectionalLight('#fff', 2.05); scene.add(sky, sun, sun.target);
  sun.target.position.set(16, 0, 7); sun.position.set(16 - 26, 62, 7 + 20); sun.castShadow = true; sun.shadow.mapSize.set(small ? 1024 : 2048, small ? 1024 : 2048); sun.shadow.radius = 3.2; sun.shadow.bias = -.0006; sun.shadow.normalBias = .03; Object.assign(sun.shadow.camera, { left: -27, right: 27, top: 24, bottom: -24, near: 20, far: 96 });
  const sheet = new T.Mesh(new T.PlaneGeometry(240, 240).rotateX(-Math.PI / 2), new T.ShadowMaterial({ color: '#3a3026', opacity: .2 })); sheet.position.set(16, BOTTOM - .02, 8); sheet.receiveShadow = true; scene.add(sheet); await pause();

  const B = O.buildBoard(Math.min(8, R.capabilities.getMaxAnisotropy()), 'half'); B.group.traverse(m => { if (!m.isMesh) return; const c = m.material.color.getHexString(); m.material = flat(m.material); m.receiveShadow = true; if (c === 'e9e5d8') m.material.color.set('#f3f0ea'); if (c === 'd0ccbe') m.material.color.set('#dcd8d0'); if (c === 'cfc9ba') m.material.color.set('#d9d4ca'); }); scene.add(B.group); await pause();
  // the bench supply stands behind the board for both circuits, with its two leads in the rails
  const supply = { c: { id: 'PS1', type: 'power_supply', params: { voltage: 5 } }, e: O.getEntry('power_supply') }; { const pins = [0, 1].map(i => { const p = O.offboardTerminalPosition(0, i, PSU); return V(p.x, 0, p.z); }), G = new T.Group(); supply.b = O.buildComponentObject(supply.c, supply.e, pins); dress(supply.b.object, m => m.material.emissiveMap); G.add(supply.b.object); G.position.y = BOTTOM; scene.add(G); O.updateComponentVisual(supply.b, supply.c, supply.e);
    [[PLUS, RED], [MINUS, BLK]].forEach(([h, c], i) => { const q = O.holePosition(O.parseHole(h)), a = pins[i], path = new T.CatmullRomCurve3([V(a.x, BOTTOM + .62, a.z + .1), V(a.x, BOTTOM + .5, a.z + .9), V(mix(a.x, q.x, .4), BOTTOM + .9, mix(a.z, q.z, .55)), V(mix(a.x, q.x, .85), 1.5, q.z - 1.3), V(q.x, 1.35, q.z - .25), V(q.x, .42, q.z)], false, 'centripetal'), w = jumper(path, c, [0, 1]); w.set(1); scene.add(w.g); }); }
  // the light falls on the board as a soft stain, not as another lamp to compute
  const halo = (() => { const c = document.createElement('canvas'); c.width = c.height = 64; const x = c.getContext('2d'), g = x.createRadialGradient(32, 32, 2, 32, 32, 32); for (const [s, a] of [[0, .85], [.25, .5], [.55, .16], [1, 0]]) g.addColorStop(s, `rgba(255,255,255,${a})`); x.fillStyle = g; x.fillRect(0, 0, 64, 64); const m = new T.Mesh(new T.PlaneGeometry(11, 11).rotateX(-Math.PI / 2), new T.MeshBasicMaterial({ map: new T.CanvasTexture(c), transparent: true, opacity: 0, depthWrite: false })); m.renderOrder = 4; m.position.y = .03; m.visible = false; scene.add(m); return m; })(); await pause();

  const N = await make(NINE, 64, 12); await pause(); let A = await make(FIRST, ...UP), old = []; const kept = new Map([['blink red ', A]]); scene.add(N.g, A.g);
  const F = { w: 0, h: 0, on: false, dirty: true, cast: true, frames: 0, k: 0, dusk: 0, ratio: Math.min(2, devicePixelRatio || 1), slow: 0, run: 0 }; let p = reduced ? 1 : 0, hold = null, T0 = null, shown = null, seen = null, ask = 0;

  // ------------------------------------------------------------ the electricity
  const digit = N.out, segs = t => 'abcdefg'.split('').filter(s => t.DS1.segments?.[s]).join('');
  // the counter is run on, unseen, until it comes round to 0, so it always starts there
  let cue = 0; const wind = ms => { const end = performance.now() + ms, E = N.engine; while (cue < 2 && performance.now() < end) { E.advance(.02, 1e-3); const z = segs(E.telemetry().components) === 'abcdef'; if (cue === 0 && !z) cue = 1; else if (cue === 1 && z) cue = 2; } return cue === 2; };
  const face = (C, t) => { const o = C.out; if (o.c.type === 'led') { const g = C.glow; O.updateComponentVisual(o.b, o.c, o.e, { ...t?.D1, ledBrightness: g }); C.glass.color.copy(C.cold).lerp(C.hot, g); } else O.updateComponentVisual(o.b, o.c, o.e, t?.DS1); F.dirty = true; };
  const run = (C, dt) => { const on = C.u === 1; if (!on) { if (C.on) { C.on = false; C.glow = 0; C.sig = ''; C.t = 0; if (C === N) cue = 0; face(C, null); } return; }
    if (C === N && cue < 2 && !wind(4)) return; C.on = true; C.t += dt; if (C.name === 'night') { const d = reduced ? 1 : smooth(ramp(C.t, .7, 2.2)); C.dusk = d; C.engine.setRuntimeParam('LDR1', 'light', mix(.9, .05, d)); } C.engine.advance(Math.min(.05, dt), STEP);
    const t = C.engine.telemetry().components; if (C === N) { const s = segs(t); if (s !== C.sig) { C.sig = s; face(C, t); } } else { const b = clamp((t.D1.ledBrightness || 0) * 1.4), g = reduced ? Math.max(b, C.glow) : C.glow + (b - C.glow) * (1 - Math.exp(-dt / (b > C.glow ? .012 : .03))), v = Math.abs(b - g) < .03 ? b : g; if (v !== C.glow) { C.glow = v; face(C, t); } } };
  const shine = () => { const C = A.u === 1 && A.out.c.type === 'led' ? A : null, g = C ? C.glow : 0; halo.visible = g > .01; if (halo.visible) { halo.material.opacity = g * .5; halo.material.color.set(LOOK[C.color] || LOOK.red); halo.position.x = C.out.at.x; halo.position.z = C.out.at.z; } const d = C?.name === 'night' ? C.dusk || 0 : 0; if (d !== F.dusk) { F.dusk = d; sky.intensity = 1.55 * (1 - .42 * d); sun.intensity = 2.05 * (1 - .55 * d); F.dirty = true; } };

  // ------------------------------------------------------------ the camera: from the corner, without perspective, then round and up to the digit
  const corners = [-.5, 31.5].flatMap(x => [-1.5, 18].flatMap(z => [BOTTOM, 0].map(y => V(x, y, z)))).concat([V(PSU.x, 2, PSU.z - 2), V(PSU.x + 6.5, 2, PSU.z - 2), V(28, 3, 2)]), look = V(), eye = V(), HOME = V();
  const aim = (yaw, el) => { eye.set(Math.sin(yaw) * Math.cos(el), Math.sin(el), Math.cos(yaw) * Math.cos(el)); cam.position.copy(look).addScaledVector(eye, 120); cam.up.set(0, 1, 0); cam.lookAt(look); cam.updateMatrixWorld(); };
  let s0 = 1, s1 = 1; const fit = () => { const { w, h } = F; look.set(16, 0, 8); aim(ISO.yaw * RAD, ISO.el * RAD); let x0 = 1e9, x1 = -1e9, y0 = 1e9, y1 = -1e9; for (const c of corners) { const q = c.clone().applyMatrix4(cam.matrixWorldInverse); x0 = Math.min(x0, q.x); x1 = Math.max(x1, q.x); y0 = Math.min(y0, q.y); y1 = Math.max(y1, q.y); }
    s0 = Math.min((w - (w < 700 ? 4 : 60)) / (x1 - x0), (h - (w < 700 ? 20 : 54)) / (y1 - y0)); HOME.copy(look).addScaledVector(V().setFromMatrixColumn(cam.matrixWorld, 0), (x0 + x1) / 2).addScaledVector(V().setFromMatrixColumn(cam.matrixWorld, 1), (y0 + y1) / 2); s1 = Math.min(w / 14, h / 9.2); };
  const DIGIT = digit.at.clone().setY(1.2), view = k => { const s = s0 * (s1 / s0) ** k; look.lerpVectors(HOME, DIGIT, (1 - (s0 / s1) ** k) / (1 - s0 / s1)); aim(mix(ISO.yaw, FACE.yaw, k) * RAD, mix(ISO.el, FACE.el, k) * RAD); cam.left = -F.w / 2 / s; cam.right = -cam.left; cam.top = F.h / 2 / s; cam.bottom = -cam.top; cam.updateProjectionMatrix(); };
  const size = () => { const w = stage.clientWidth, h = stage.clientHeight; if (!w || !h || w === F.w && h === F.h) return; F.w = w; F.h = h; R.setPixelRatio(F.ratio); R.setSize(w, h, false); fit(); F.dirty = true; };
  // a machine that cannot keep up while the picture moves gets fewer pixels, not fewer frames
  const pace60 = dt => { if (F.run++ < 8) return; F.slow += (dt - F.slow) * .12; if (F.slow > .026 && F.ratio > 1) { F.ratio = Math.max(1, F.ratio * .8); F.slow = 0; F.run = -20; F.w = 0; } };

  // ------------------------------------------------------------ where the scroll is in the story, with a request in it
  // A request takes the place of the first circuit. Asked for before the counter begins, that is all there is to it. Asked for later, it stands until you scroll back to where the first circuit was,
  // or it plays its own way to the counter over what is left of the scroll, if enough is left. A counter asked for early stands until the scroll catches up with it. Out of sight, the scroll has it again.
  const where = () => { if (!hold) return p; if (hold.count) { if (p >= LIVE + .02) hold = null; return hold ? Math.max(p, LIVE + .02) : p; } if (p <= OUT[0]) { hold = null; return p; } return hold.room && p > hold.p ? mix(OUT[0], 1, (p - hold.p) / (1 - hold.p)) : OUT[0]; };
  const tell = C => { if (C === shown) return; shown = C; cv.setAttribute('aria-label', { blink: 'A breadboard seen from its corner. A 555 timer blinks a light.', night: 'A breadboard with a photoresistor, an LM358 and a light.', steady: 'A breadboard with a resistor and a light.', count: 'A breadboard with a 555 timer, a CD4026 counter and a seven-segment digit that counts from 0 to 9.' }[C.name]); seen?.(C.name, C.text); };
  const pace = (a, b, d) => a < b ? Math.min(b, a + d) : Math.max(b, a - d);
  function frame(dt) {
    size(); if (!F.w) return; const s = story(where()); let a = s.a, n = s.n, k = s.k;
    if (T0) { T0.t += dt; a = T0.t < T0.wait ? A.u : pace(A.u, s.a, dt / .85); n = pace(N.u, s.n, dt / (s.n > N.u ? .95 : .6)); if (s.n > N.u && T0.t < T0.wait) n = N.u; k = mix(T0.k, s.k, smooth(clamp(T0.t / 1.2))); old = old.filter(c => { c.set(pace(c.u, 0, dt / .6)); F.cast = true; run(c, dt); if (c.u > 0) return true; scene.remove(c.g); return false; }); if (T0.t > 1.2 && a === s.a && n === s.n && !old.length) T0 = null; }
    if (A.set(a)) F.cast = true; if (N.set(n)) F.cast = true; run(A, dt); run(N, dt); if (cue < 2 && N.u < 1 && n > 0) wind(1.5); shine(); if (k !== F.k) { F.k = k; F.dirty = true; } if (F.cast) F.dirty = true;
    tell(s.n > s.a ? N : A); if (!F.dirty) { F.run = 0; F.slow = 0; return; } if (dt) pace60(dt); view(F.k); if (F.cast) R.shadowMap.needsUpdate = true; R.render(scene, cam); F.dirty = F.cast = false; F.frames++;
  }
  let id = 0, last = 0; const loop = now => { if (!F.on) return; id = requestAnimationFrame(loop); const dt = Math.min(.05, Math.max(0, now - last) / 1000); last = now; frame(dt); };
  const settle = () => { T0 = null; hold = null; for (const c of old) scene.remove(c.g); old = []; F.dirty = F.cast = true; };
  // a still picture, for reduced motion: run the solver to something worth seeing, then draw once
  const still = () => { settle(); hold = ask ? { p: 1, room: false } : null; if (A.name === 'count' || !ask) hold = null; const s = story(where()); A.set(s.a); N.set(s.n); F.k = s.k; if (N.u === 1) { while (!wind(50)); N.engine.advance(2.2, 1e-3); } for (const C of [A, N]) if (C.u === 1) for (let i = 0; i < 40; i++) { run(C, .025); if (C !== N && C.name !== 'night' && C.glow > .9) break; } frame(0); };

  const api = { frames: () => F.frames, drawn: () => F.frames > 0, watch(fn) { seen = fn; if (shown) fn(shown.name, shown.text); },   // fn(kind, the line that asks for it), now and whenever the board shows another circuit
     get state() { return { p, q: where(), k: F.k, a: A.u, n: N.u, A: A.text, sig: N.sig, glow: A.glow, on: [A.on, N.on], hold: !!hold, moving: !!T0, frames: F.frames, calls: R.info.render.calls, tris: R.info.render.triangles, programs: R.info.programs.length, s0, s1 }; },
    play(on) { if (reduced) { if (on) { size(); F.dirty = true; frame(0); } return; } if (on === F.on) return; F.on = on; cancelAnimationFrame(id); if (on) { last = performance.now(); id = requestAnimationFrame(loop); } else { const r = stage.getBoundingClientRect(); if (r.bottom < 0 || r.top > innerHeight) settle(); } },   // another tab in front is not out of sight
    
    async build(text) { const Q = read(text), me = ++ask; if (!Q.layout) return false; if (Q.name === 'count') { N.text = text; shown = null; if (reduced) { ask = 0; still(); return true; } if (N.on) { N.on = false; cue = 0; N.sig = ''; face(N, null); } if (p < LIVE + .02) { hold = { count: true }; T0 = { t: 0, wait: A.u > 0 ? .5 : 0, k: F.k }; } return true; }
      const id = `${Q.name} ${Q.color} ${/slow/.test(text) ? 's' : /fast|quick/.test(text) ? 'f' : ''}`; let C = kept.get(id); if (!C) { C = await make(text, ...UP); kept.set(id, C); await R.compileAsync(C.g, cam, scene); } if (me !== ask) return true; C.text = text;
      if (reduced) { scene.remove(A.g); A = C; scene.add(A.g); still(); return true; }
      const was = A.u > 0 || N.u > 0; if (C !== A) { if (A.u > 0) old.push(A); else scene.remove(A.g); old = old.filter(c => c !== C); A = C; scene.add(A.g); } else if (A.u === 1) return true;
      hold = p > OUT[0] ? { p, room: p < .6 } : null; T0 = { t: 0, wait: was ? .5 : 0, k: F.k }; shown = null; F.dirty = true; return true; } };

  // ------------------------------------------------------------ ready: every shader compiled and every buffer sent before it is seen
  size(); view(0); A.set(1); N.set(1); halo.visible = true; await R.compileAsync(scene, cam); await pause(); if (reduced) still(); else { A.set(1); N.set(1); R.shadowMap.needsUpdate = true; R.render(scene, cam); await pause(); A.set(1); N.set(0); halo.visible = false; frame(0); }
  while (!wind(6)) await pause();
  // 0 where the pin takes hold and 1 where it lets go. The two places move with the window and with the caption; track() reads these arrays each time, so they are kept up to date in place
  const fig = stage.closest('figure'), pin = stage.closest('.pin'), from = [0, 0], to = [1, 1], ends = () => { const top = parseFloat(getComputedStyle(pin).top) || 0; from[0] = top / innerHeight; to[0] = (top + pin.offsetHeight) / innerHeight; };
  if (reduced) new ResizeObserver(() => { size(); frame(0); }).observe(stage); else { ends(); track(fig, x => { p = x; }, { from, to }); new ResizeObserver(ends).observe(pin); addEventListener('resize', ends); }
  cv.addEventListener('webglcontextrestored', () => { F.dirty = F.cast = true; if (reduced) frame(0); });
  return api;
}
