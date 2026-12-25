// Figure 3: the queens of Theorem 10, one move at a time. The scroll carries each queen from beside the board to her square; the squares she is the first to reach
// turn from blank paper to red, and stay red while anybody covers them. The placement comes from queens.js and everything here is worked out from it: the order, the moves, the counts, the size of the pieces.
import * as T from '../../lib/three/three.module.min.js';
import { track, clamp, mix, ramp, smooth } from '../scroll.js';
import { N, QUEENS } from './queens.js';
const C = QUEENS.length, H = N / 2, V = (x = 0, y = 0, z = 0) => new T.Vector3(x, y, z), num = n => n.toLocaleString('en-US');

// ---------------------------------------------------------------- the mathematics
const sees = ([a, b], x, y) => x === a || y === b || x - y === a - b || x + y === a + b, far = ([a, b], x, y) => Math.max(Math.abs(x - a), Math.abs(y - b));
const REACH = QUEENS.map(q => { const s = []; for (let y = 0; y < N; y++) for (let x = 0; x < N; x++) if (sees(q, x, y)) s.push(y * N + x); return s; }), by = new Uint8Array(N * N); REACH.forEach(s => s.forEach(i => by[i]++));
// the order: always the queen who reaches the most new squares, and at the very end the one who closes the fewest
const ORDER = (() => { const own = REACH.map(s => s.filter(i => by[i] === 1).length), end = own.indexOf(Math.min(...own)), got = new Set(), left = new Set(QUEENS.keys()), o = []; left.delete(end);
  while (left.size) { let best = -1, most = -1; for (const k of left) { const n = REACH[k].filter(i => !got.has(i)).length; if (n > most) { most = n; best = k; } } left.delete(best); REACH[best].forEach(i => got.add(i)); o.push(best); } return [...o, end]; })();
// the clock runs 0..1: queen k sets off at k, stands after MOVE, and her reach runs out over the board during WAVE
const MOVE = 2.3, WAVE = 1.5, SPAN = C - 1 + MOVE + WAVE, WHEN = new Float32Array(N * N).fill(9); ORDER.forEach((q, k) => REACH[q].forEach(i => WHEN[i] = Math.min(WHEN[i], (k + MOVE + WAVE * far(QUEENS[q], i % N, i / N | 0) / (N - 1)) / SPAN)));
const SORTED = Float32Array.from(WHEN).sort(), reached = u => { let a = 0, b = SORTED.length; while (a < b) { const m = a + b >> 1; SORTED[m] <= u + 1e-6 ? a = m + 1 : b = m; } return a; }, standing = u => clamp(Math.floor(u * SPAN - MOVE + 1 + 1e-6), 0, C);

// ---------------------------------------------------------------- the piece: a turned queen, 1 wide at the foot, with a cut coronet and a ball
const TALL = 2.42;
function piece() {
  const P = [[0, 0], [.5, 0], [.5, .1], [.485, .14], [.44, .17], [.43, .21], [.445, .25], [.425, .31], [.36, .38], [.3, .45], [.285, .5], [.235, .62], [.195, .8], [.17, 1], [.155, 1.22], [.15, 1.4], [.16, 1.48], [.27, 1.51], [.285, 1.545], [.27, 1.58], [.19, 1.6], [.205, 1.63], [.235, 1.66], [.205, 1.69], [.165, 1.71], [.17, 1.78], [.2, 1.92], [.255, 2.07], [.3, 2.17], [.285, 2.19], [.2, 2.1], [.13, 2.14], [.07, 2.21], [.05, 2.23], [.085, 2.265], [.1, 2.32], [.085, 2.375], [.05, 2.408], [0, TALL]];
  const g = new T.LatheGeometry(P.map(p => new T.Vector2(...p)), 72); g.rotateX(Math.PI / 2); const p = g.attributes.position;
  for (let i = 0; i < p.count; i++) { const r = Math.hypot(p.getX(i), p.getY(i)), z = p.getZ(i); if (z > 2.12 && r > .27) p.setZ(i, z - .11 * (1 - Math.abs(Math.sin(Math.atan2(p.getY(i), p.getX(i)) * 4.5))) ** 1.6); } // nine points
  g.computeVertexNormals(); return g;
}
// big enough to read, never so big that two neighbours touch
const WIDE = (() => { let d = 99; QUEENS.forEach((a, i) => QUEENS.forEach((b, j) => { if (j > i) d = Math.min(d, Math.hypot(a[0] - b[0], a[1] - b[1])); })); return clamp(d * .66, 1.2, 2.7); })();

// ---------------------------------------------------------------- the board: one plane whose squares are drawn in the shader, so they stay sharp at any size
const RIM = 1, THICK = .8;
function board() {
  const tex = (a, type) => { const t = new T.DataTexture(a, N, N, T.RedFormat, type); t.needsUpdate = true; return t; }, red = new Uint8Array(N * N), col = c => ({ value: new T.Color(c) });
  const u = { uWhen: { value: tex(WHEN, T.FloatType) }, uRed: { value: tex(red, T.UnsignedByteType) }, uT: { value: 0 }, uL: { value: Array.from({ length: 5 }, () => new T.Vector4()) }, cA: col('#f3bdb6'), cB: col('#df5a4e'), cP: col('#ffffff'), cI: col('#1b1713'), cR: col('#e8776c'), cD: col('#a3190e') };
  const m = new T.MeshStandardMaterial({ roughness: .85, metalness: 0 }); m.onBeforeCompile = s => { Object.assign(s.uniforms, u);
    s.vertexShader = s.vertexShader.replace('#include <common>', '#include <common>\nvarying vec2 vS;').replace('#include <begin_vertex>', `#include <begin_vertex>\nvS = position.xy + ${H.toFixed(1)};`);
    s.fragmentShader = s.fragmentShader.replace('#include <common>', `#include <common>
      varying vec2 vS; uniform sampler2D uWhen, uRed; uniform float uT; uniform vec4 uL[5]; uniform vec3 cA, cB, cP, cI, cR, cD;
      // one square: its colour, and how far it has turned from paper to red. uRed is how far it has gone back to paper, because its queen was lifted off. The squares of a queen in uL are darker, spreading out from her
      float hers(ivec2 c) { float r = 0.; for (int n = 0; n < 5; n++) { vec4 L = uL[n]; if (L.w <= 0.) continue; ivec2 d = abs(c - ivec2(L.xy + .5)); if (d.x == 0 || d.y == 0 || d.x == d.y) r = max(r, L.w * clamp((L.z - float(max(d.x, d.y))) / 2. + .5, 0., 1.)); } return r; }
      vec4 sq(ivec2 c) { c = clamp(c, ivec2(0), ivec2(${N - 1})); float t = texelFetch(uWhen, c, 0).r, a = smoothstep(t - ${(.3 / SPAN).toFixed(5)}, t, uT + 1e-5); bool dark = (c.x + c.y) % 2 == 0; float r = hers(c); a = max(a, r) * (1. - texelFetch(uRed, c, 0).r); return vec4(mix(cP, mix(dark ? cB : cA, dark ? cD : cR, r), a), a); }`)
    .replace('#include <map_fragment>', `
      vec2 fw = max(fwidth(vS), 1e-4), p = vS - .5, f = clamp((fract(p) - .5) / fw + .5, 0., 1.); ivec2 i = ivec2(floor(p));
      vec4 s = mix(mix(sq(i), sq(i + ivec2(1, 0)), f.x), mix(sq(i + ivec2(0, 1)), sq(i + ivec2(1, 1)), f.x), f.y); vec3 k = s.rgb;
      vec2 e = abs(fract(vS - .5) - .5), l = 1. - clamp(e / fw, 0., 1.); k = mix(k, cI, max(l.x, l.y) * .17 * (1. - s.a)); // ruled paper until somebody reaches it
      // a white margin, so that a queen on the edge stands on the board, and a thin line round the squares
      vec2 b = clamp(min(vS, ${N.toFixed(1)} - vS) / fw + .5, 0., 1.); vec2 m = clamp((vS + ${RIM.toFixed(2)} - .3) / fw + .5, 0., 1.) * clamp((${N.toFixed(1)} + ${RIM.toFixed(2)} - .3 - vS) / fw + .5, 0., 1.); k = mix(mix(cI, cP, m.x * m.y), k, b.x * b.y);
      vec2 q = abs(vS - ${H.toFixed(1)}) - ${H.toFixed(1)}; float z = max(q.x, q.y); k = mix(k, cI, clamp(1. - abs(z) / max(fwidth(z), .05), 0., 1.) * .55); diffuseColor.rgb *= k;`); };
  const g = new T.Group(), top = new T.Mesh(new T.PlaneGeometry(N + 2 * RIM, N + 2 * RIM), m), slab = new T.Mesh(new T.BoxGeometry(N + 2 * RIM, N + 2 * RIM, THICK), new T.MeshStandardMaterial({ color: '#1b1713', roughness: .6 })); top.receiveShadow = true; top.position.z = .004; slab.position.z = -THICK / 2; slab.castShadow = true; g.add(slab, top); return { g, u, red };
}

export async function queens(stage, { reduced, say }) {
  const [cv, ink] = stage.querySelectorAll('canvas'), g = ink.getContext('2d'), R = new T.WebGLRenderer({ canvas: cv, antialias: true, alpha: true }); R.setClearColor(0, 0); R.shadowMap.enabled = true; R.shadowMap.type = T.PCFSoftShadowMap; R.toneMapping = T.NoToneMapping;
  // the light of Figures 1 and 5; the board turns under it
  const scene = new T.Scene(), cam = new T.PerspectiveCamera(14, 1, 10, 900); cam.up.set(0, 0, 1); scene.add(new T.HemisphereLight('#ffffff', '#d8d2c8', 1.5)); const sun = new T.DirectionalLight('#fff', 2.1), rim = new T.DirectionalLight('#fff', .9); rim.position.set(3, 2, 1.5); sun.position.set(-34, -46, 92); scene.add(sun, rim);
  sun.castShadow = true; sun.shadow.mapSize.set(2048, 2048); sun.shadow.radius = 3; sun.shadow.bias = -.0006; sun.shadow.normalBias = .03; Object.assign(sun.shadow.camera, { left: -42, right: 42, top: 42, bottom: -42, near: 40, far: 180 });
  const B = board(), sheet = new T.Mesh(new T.PlaneGeometry(200, 200), new T.ShadowMaterial({ color: '#3a3026', opacity: .2 })); sheet.position.z = -THICK; sheet.receiveShadow = true; scene.add(sheet, B.g);
  const Q = new T.InstancedMesh(piece(), new T.MeshStandardMaterial({ color: '#2b262a', roughness: .36, metalness: 0 }), C); Q.castShadow = true; // a shadow falling on black only looks like a chip
  Q.frustumCulled = false; B.g.add(Q);
  const home = QUEENS.map(([a, b]) => V(a + .5 - H, b + .5 - H, 0)), side = Math.ceil(C / 2), off = H + RIM + WIDE * .75, FLY = [.12, .82], LIFT = 3.6; // they wait on the page, along the two far edges
  const seat = ORDER.map((_, k) => k < side ? V(-H + WIDE / 2 + (k + .5) * (N - WIDE) / side, off, -THICK) : V(off, H - WIDE / 2 - (k - side + .5) * (N - WIDE) / (C - side), -THICK)), place = []; ORDER.forEach((q, k) => place[q] = k);
  // nobody is carried through anybody: where two would touch on the way, one of them trades her waiting place for another
  const clash = () => { let n = 0, who = -1; const p = V(), o = V(), way = (v, k, s) => v.lerpVectors(seat[k], home[ORDER[k]], smooth(ramp(ramp(s, k, k + MOVE), ...FLY))); for (let k = 0; k < C; k++) for (let s = k + .2; s < k + MOVE; s += .15) { way(p, k, s); for (let j = 0; j < C; j++) if (j !== k && Math.hypot(way(o, j, s).x - p.x, o.y - p.y) < WIDE * .85) { n++; who = k; } } return [n, who]; }, trade = (a, b) => [seat[a], seat[b]] = [seat[b], seat[a]];
  for (let i = 0, [n, k] = clash(); n && i < 12; i++) { let to = -1, low = n; for (let j = 0; j < C; j++) if (j !== k) { trade(k, j); const [m] = clash(); if (m < low) { low = m; to = j; } trade(k, j); } if (to < 0) break; trade(k, to); [n, k] = clash(); }
  // seen from the quarter where the fewest queens stand in front of one another
  const TURN = (() => { let best = .5, low = 1e9; for (let a = .36; a < .7; a += .02) { const P = home.map(p => [p.x * Math.cos(a) - p.y * Math.sin(a), (p.x * Math.sin(a) + p.y * Math.cos(a)) * .6]); let n = 0; P.forEach((p, i) => P.forEach((q, j) => { if (j < i) n += Math.max(0, 1 - Math.abs(p[0] - q[0]) / WIDE) * Math.max(0, 1 - Math.abs(p[1] - q[1]) / WIDE / 2.1); })); if (n < low) { low = n; best = a; } } return best; })();

  // ---- state: the clock (scroll), the turn (scroll, or the hand once it has touched), and who has been lifted off
  const up = new Set(), lift = new Float32Array(C), glow = new Float32Array(N * N), want = new Uint8Array(N * N), pos = QUEENS.map(() => V()); let clock = 0, goal = 0, turn = TURN, hand = null, taken = false, hot = -1, key = -1, on = false, frame = 0, w = 0, h = 0, dirty = true, drawn = false, last = 0, words = '', unit = 10, big = WIDE, brim = 0;
  const tell = (t, aloud) => { if (t === words) return; words = t; say.setAttribute('aria-live', aloud ? 'polite' : 'off'); say.textContent = t; };
  const facts = q => `She covers the ${num(REACH[q].length)} darker squares, and ${num(REACH[q].filter(i => by[i] === 1).length)} of them nobody else does.`;
  const count = aloud => { if (up.size) { const n = want.reduce((a, b) => a + b, 0); tell(`Without ${up.size === 1 ? 'her' : `these ${up.size}`}, nobody reaches the ${n === 1 ? 'one white square' : `${num(n)} white squares`}.`, true); } else if (hot >= 0 && !grip) tell(facts(hot), false); else tell(`${standing(clock)} placed, ${num(reached(clock))} squares reached.`, aloud); };
  const toggle = q => { up.has(q) ? up.delete(q) : up.add(q); taken = true; hot = -1; want.fill(0); if (up.size) { const c = by.slice(); up.forEach(k => REACH[k].forEach(i => c[i]--)); c.forEach((v, i) => want[i] = v ? 0 : 1); } dirty = true; count(true); };

  const size = () => { const W = cv.clientWidth, Y = cv.clientHeight; if (!W || W === w && Y === h) return; w = W; h = Y; const phone = w < 700, el = phone ? .78 : .62, dir = V(0, -Math.cos(el), Math.sin(el)); R.setPixelRatio(Math.min(2, devicePixelRatio || 1)); R.setSize(w, h, false); const D = R.getPixelRatio(); ink.width = w * D; ink.height = h * D; g.setTransform(D, 0, 0, D, 0, 0); big = WIDE * (phone ? 1.18 : 1); cam.aspect = w / h; cam.clearViewOffset();
    // back away until the board, and a queen lifted at its corner, fit at every angle it can be turned to
    const r = Math.hypot(H + RIM, H + RIM), pts = []; for (let i = 0; i < 32; i++) { const a = i * Math.PI / 16; pts.push(V(Math.cos(a) * r, Math.sin(a) * r, -THICK), V(Math.cos(a) * r * .97, Math.sin(a) * r * .97, big * TALL + LIFT)); } const t = Math.tan(cam.fov * Math.PI / 360), q = V(); let d = 300, x1, y0, y1;
    for (let n = 0; n < 30; n++) { cam.position.copy(dir).multiplyScalar(d); cam.lookAt(0, 0, 0); cam.updateMatrixWorld(); x1 = 0; y0 = 9; y1 = -9; for (const p of pts) { q.copy(p).applyMatrix4(cam.matrixWorldInverse); const y = q.y / -q.z / t; x1 = Math.max(x1, Math.abs(q.x / -q.z / t / cam.aspect)); y0 = Math.min(y0, y); y1 = Math.max(y1, y); } const k = Math.max(x1 / (1 - 52 / w), (y1 - y0) / 2 / (1 - 8 / h)); d *= 1 + (k - 1) * .9; if (Math.abs(k - 1) < .001) break; }
    cam.setViewOffset(w, h, 0, -(y0 + y1) / 2 * h / 2, w, h); cam.updateProjectionMatrix(); unit = h / 2 / t / d; brim = big * unit * .5 * Math.sin(el); dirty = true; };
  const px = (p, z) => { const q = V(p.x, p.y, p.z + z).applyMatrix4(B.g.matrixWorld).project(cam); return [(q.x + 1) / 2 * w, (1 - q.y) / 2 * h, q.z]; };
  // the queen under the pointer: the nearest one whose upright, foot to ball, passes within reach of it
  const at = (e, slack) => { const b = ink.getBoundingClientRect(), x = e.clientX - b.left, y = e.clientY - b.top; let best = -1, near = 9; for (let q = 0; q < C; q++) { if (place[q] >= standing(clock)) continue; const a = px(home[q], 0), c = px(pos[q], big * TALL), t = clamp((y - a[1]) / (c[1] - a[1] || 1)), d = Math.hypot(x - mix(a[0], c[0], t), y - mix(a[1], c[1], t)), r = Math.max(slack, big * unit * mix(.5, .24, t) + 2); if (d < r && (slack > 10 ? d / 1e3 : a[2]) < near) { near = slack > 10 ? d / 1e3 : a[2]; best = q; } } return best; }; // measured from her own square, so a second click in the same place puts her back

  const M = new T.Matrix4(), S = V();
  const draw = () => { const u = B.u, s = clock * SPAN; u.uT.value = clock; B.g.rotation.z = turn; B.g.updateMatrixWorld();
    ORDER.forEach((q, k) => { const t = ramp(s, k, k + MOVE), go = smooth(ramp(t, ...FLY)), p = pos[q]; p.lerpVectors(seat[k], home[q], go); p.z = mix(-THICK, 0, ramp(go, 0, .2)) + 2.4 * (smooth(ramp(t, 0, .34)) - ramp(t, .7, 1) ** 2) + LIFT * smooth(lift[q]); Q.setMatrixAt(q, M.compose(p, Q.quaternion, S.setScalar(big))); });
    Q.instanceMatrix.needsUpdate = true;
    // the darker squares: hers, if one is pointed at; if not, those of the queens who have just been placed
    const L = u.uL.value; L.forEach(v => v.w = 0); const who = key >= 0 ? key : hot; if (who >= 0 && !up.has(who)) L[0].set(...QUEENS[who], N, 1); else if (!up.size) for (let k = 0, n = 0; k < C && n < 5; k++) { const a = s - k - MOVE; if (a <= 0) break; const o = 1 - ramp(a, .9, WAVE); if (o > 0) L[n++].set(...QUEENS[ORDER[k]], a / WAVE * N, o); }
    R.render(scene, cam); drawn = true;
    // a plumb line from the foot of a lifted queen to the square she left, on the flat canvas above
    g.clearRect(0, 0, w, h); g.strokeStyle = '#1b1713'; g.lineWidth = 1.2; for (let q = 0; q < C; q++) if (lift[q] > 0) { const a = px(home[q], 0), b = px(pos[q], 0), y = b[1] + brim; if (y >= a[1]) continue; g.beginPath(); g.moveTo(a[0], a[1]); g.lineTo(b[0], y); g.stroke(); } };
  const loop = now => { if (!on) return; frame = requestAnimationFrame(loop); const dt = Math.min(.05, (now - last) / 1000); last = now; size(); if (!w) return;
    // a queen lifted before the board is full brings the others in; until then the clock is the scroll
    const c = taken ? Math.min(1, clock + (reduced ? 1 : dt * 1.3)) : reduced ? goal : clock + clamp(goal - clock, -dt * 1.1, dt * .55); if (c !== clock) { clock = c; dirty = true; } const a = hand ?? TURN + sway; if (a !== turn) { turn = a; dirty = true; if (hand === null && hot >= 0 && at({ clientX: mx, clientY: my }, 0) !== hot) point(-1); }
    for (let q = 0; q < C; q++) { const g = up.has(q) && clock >= 1 ? 1 : 0; if (lift[q] !== g) { lift[q] = reduced ? g : g ? Math.min(1, lift[q] + dt * 3.4) : Math.max(0, lift[q] - dt * 3.4); dirty = true; } }
    let paint = false; const step = reduced ? 1 : dt * 5; for (let i = 0; i < glow.length; i++) { const g = clock >= 1 ? want[i] : 0; if (glow[i] !== g) { glow[i] = g ? Math.min(1, glow[i] + step) : Math.max(0, glow[i] - step); B.red[i] = glow[i] * 255; paint = true; } } if (paint) { B.u.uRed.value.needsUpdate = true; dirty = true; }
    if (dirty) { dirty = false; draw(); if (!up.size && key < 0) count(false); } };

  // ---- the hand: across turns the board, a click lifts a queen off or puts her back
  let grip = null, mx = -1, my = -1; const point = q => { if (q !== hot) { hot = q; dirty = true; } ink.style.cursor = q >= 0 ? 'pointer' : 'grab'; };
  ink.addEventListener('pointerdown', e => { if (e.button) return; grip = { x: e.clientX, y: e.clientY, turn, moved: false }; ink.setPointerCapture(e.pointerId); keys = false; if (key >= 0) { key = -1; dirty = true; } });
  ink.addEventListener('pointermove', e => { if (grip) { const d = e.clientX - grip.x; if (!grip.moved && Math.abs(d) > 5) { grip.moved = true; grip.x = e.clientX; } if (grip.moved) { hand = grip.turn + (e.clientX - grip.x) / (unit * H); hot = -1; ink.style.cursor = 'grabbing'; } } else if (e.pointerType === 'mouse' && (e.clientX !== mx || e.clientY !== my)) { mx = e.clientX; my = e.clientY; point(at(e, 0)); } }); // a page sliding under a still pointer is not pointing
  ink.addEventListener('pointerup', e => { const g = grip; grip = null; if (!g) return; if (!g.moved && Math.abs(e.clientY - g.y) < 8) { const q = at(e, e.pointerType === 'mouse' ? 0 : 18); if (q >= 0) toggle(q); } ink.style.cursor = 'grab'; });
  ink.addEventListener('pointercancel', () => grip = null); ink.addEventListener('pointerleave', () => { if (!grip) point(-1); });
  // the keyboard: left and right choose a queen by column, up and down turn the board, Enter lifts her, Escape puts everyone back. After a click, up and down still scroll the page.
  let keys = false; ink.addEventListener('focus', () => keys = ink.matches(':focus-visible')); const row = [...QUEENS.keys()].sort((a, b) => QUEENS[a][0] - QUEENS[b][0] || QUEENS[a][1] - QUEENS[b][1]);
  ink.addEventListener('keydown', e => { const s = { ArrowLeft: -1, ArrowRight: 1 }[e.key], d = { ArrowUp: 1, ArrowDown: -1 }[e.key]; if (e.metaKey || e.ctrlKey || e.altKey) return;
    if (s) { keys = taken = true; key = row[(row.indexOf(key) + s + (key < 0 && s < 0 ? 1 : 0) + C) % C]; if (!up.size) tell(`Column ${QUEENS[key][0] + 1}, row ${QUEENS[key][1] + 1}. ${facts(key)}`, true); } else if (d && keys) hand = turn + d * .08; else if ((e.key === 'Enter' || e.key === ' ') && key >= 0) toggle(key); else if (e.key === 'Escape' && up.size) { const [q] = up; up.clear(); up.add(q); toggle(q); } else return; e.preventDefault(); dirty = true; });
  ink.addEventListener('blur', () => { if (key >= 0) { key = -1; dirty = true; } });

  // ---- the scroll: the first queen sets off when enough of the board is in the window to see her land, the last one stands when all of it is; the board goes on turning a little all the way past
  let sway = 0; track(stage, p => goal = p, { ...(innerWidth <= 700 ? { from: [.8, 0], to: [.4, .5] } : { from: [.74, 0], to: [.45, .5] }) }); track(stage, p => sway = mix(-.22, .22, p), { rest: .5 });
  cv.addEventListener('webglcontextrestored', () => dirty = true); if (reduced) clock = goal = 1; size();
  return { drawn: () => drawn, play(v) { if (v === on) return; on = v; cancelAnimationFrame(frame); if (on) { last = performance.now(); dirty = true; frame = requestAnimationFrame(loop); }
    // out of sight, the board goes back to the scroll
    else { const r = stage.getBoundingClientRect(); if (r.bottom < 0 || r.top > innerHeight) { hand = null; taken = false; key = hot = -1; if (up.size) { up.clear(); want.fill(0); count(false); } } } }, toggle, snap: () => { size(); draw(); return cv.toDataURL('image/webp', .86); } /* the still picture is taken with this */, state: () => ({ clock, turn, up: [...up], words }) };
}
