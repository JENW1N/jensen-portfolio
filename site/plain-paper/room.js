// Figure 12. Three places from the game's own scan, each cut out like an architect's section model and seen in orthographic view on the page.
// One box stands still and the scroll turns it. To change places the cut sinks until only the plan is left, the next plan runs in through the far face while the last one
// leaves through the near one (out of my room by the door into the lift lobby, then into the corridor), and the cut rises again. So a wall is always whole up to the cut.
// All of that is a function of the scroll alone; only the figures live in time.
import * as THREE from '../lib/three/three.module.min.js';
import { createIso } from '../assets/pee/iso.js';
import { AndersonAnimator } from '../assets/pee/anderson.js';
import { BillAnimator } from '../assets/pee/bill.js';
import { EthanAnimator } from '../assets/pee/ethan.js';
import { track, clamp, mix, ramp, smooth } from './scroll.js';

const RAD = Math.PI / 180, V = (x = 0, y = 0, z = 0) => new THREE.Vector3(x, y, z), hex = s => [1, 3, 5].map(i => parseInt(s.slice(i, i + 2), 16) / 255);
const SLAB = .15, TOP = 1.8, LOW = .05, CUT = [.13, .13, .13], WOOD = [.2, .2, .2], EDGE = [[.17, .17, .17], [.1, .1, .1]];   // the base, the cut, the lowest cut; how much light the cut through a wall takes, what a cupboard covers on the plan, the two sides of the base
// where each figure stands (local metres, the far corner is 0, 0), how near it may come to a cut face, where his light hangs from there and how strong it is, and from which moment he is met: he is made facing the reader who comes in
const PLACES = [
  { id: 'room', who: 'anderson', at: [-1.35, 1.99], reach: .25, from: 0, lamp: [-.8, 1.75, .95, 3.7], notch: [1.4, 1.36], say: 'My room, with Anderson.' },
  { id: 'lobby', who: 'ethan', at: [-3.7, 2.55], reach: .8, tree: -2.45, lamp: [-.55, 1.7, .75, 3.3], from: .44, say: 'The lift lobby, with Ethan.' },
  { id: 'hall', who: 'bill', at: [-1.02, 3.3], reach: .25, lamp: [-.8, 1.8, .75, 3.2], from: .78, say: 'The corridor, with Bill.' }];
// the angle; when each change happens, and in it: the cut goes down, the plans move, the box gets its new depth, the cut comes up. notch: the corner of the box where the room has nothing
const TURN = [[0, 122], [.3, 150], [.38, 150], [.64, 118], [.72, 118], [1, 150]], GO = [[.24, .44], [.58, .78]], STEP = { down: [0, .38], run: [.28, .72], deep: [.68, .92], up: [.64, 1] }, RANGE = [112, 158];
// how far the aura reaches, in cells: little at first sight, most in the middle of a place, drawn in while the places change
const AURA = [[0, 8], [.12, 14], [.24, 10], [.33, 5], [.44, 9], [.51, 15], [.58, 10], [.67, 5], [.78, 9], [.9, 15], [1, 13]];
const rnd = n => { const x = Math.sin(n * 127.1 + 11.7) * 43758.5453; return x - Math.floor(x); };
const key = (K, p) => { let i = 0; while (i < K.length - 2 && p > K[i + 1][0]) i++; return mix(K[i][1], K[i + 1][1], smooth(ramp(p, K[i][0], K[i + 1][0]))); };

export async function room(stage, { reduced, say }) {
  const cv = document.createElement('canvas'); cv.setAttribute('role', 'img'); cv.setAttribute('aria-label', 'A scan of my dorm in the game’s red night, cut open and seen from above: my room with Anderson in it, then the lift lobby with Ethan, then the corridor with Bill. Their eyes glow, and the red breaks into characters on the page.'); cv.style.pointerEvents = 'none'; stage.style.touchAction = 'pan-y'; stage.prepend(cv);
  const S = createIso(cv); if (!S) throw Error('no WebGL'); const A = f => new URL('../assets/pee/' + f, import.meta.url);
  let W = 0, H = 0, on = false, dead = false, p = 0, dirty = true, shown = false, raf = 0, last = 0, sorted = null, drag = 0, dragTo = 0, named = -1, tick = 0, time = 3.1, fresh = false, slow = 0, fine = 2;

  // ---- the solid part of a place: walls and cupboards behind the scan in the scan's own colours, so that no hole shows the page, and their cut tops
  const solid = (pl, h) => { const [L, top, D] = h.size, out = [], cap = [], v = (P, c) => out.push(...P, ...c), quad = (a, b, c, d, ca, cb, cc, cd) => { v(a, ca); v(b, cb); v(c, cc); v(a, ca); v(c, cc); v(d, cd); };
    const lid = (to, a, b, c, d, y, col) => to.push(...[[a, c], [b, c], [b, d], [a, c], [b, d], [a, d]].flatMap(([x, z]) => [x, y, z, ...col]));
    const patch = (nu, nv, code, at) => { const s = atob(code), col = (i, j) => { const o = (j * (nu + 1) + i) * 3; return [s.charCodeAt(o) / 255, s.charCodeAt(o + 1) / 255, s.charCodeAt(o + 2) / 255]; }; for (let j = 0; j < nv; j++) for (let i = 0; i < nu; i++) quad(at(i / nu, j / nv), at((i + 1) / nu, j / nv), at((i + 1) / nu, (j + 1) / nv), at(i / nu, (j + 1) / nv), col(i, j), col(i + 1, j), col(i + 1, j + 1), col(i, j + 1)); };
    patch(...h.floor.n, h.floor.c, (u, w) => [mix(-L, 0, u), -.02, mix(0, D, w)]);
    for (const f of h.faces) patch(...f.n, f.c, (u, w) => f.k === 'x' ? [f.at, w * top, mix(f.u[0], f.u[1], u)] : [mix(f.u[0], f.u[1], u), w * top, f.at]);
    for (const [a, b, c, d] of h.solids) { lid(cap, a - .012, b, c, d + .012, top + .001, CUT); } for (const [a, b, c, d] of h.flat) lid(out, a, b, c, d, LOW - .012, WOOD);
    pl.size = h.size; pl.lip = h.lip; pl.solids = h.solids; pl.flat = h.flat; pl.under = new Float32Array(out); pl.caps = new Float32Array(cap); };

  // ---- the figures: the game's own animators, standing where they are put
  const make = { anderson: j => new AndersonAnimator(j.anderson), bill: j => new BillAnimator(j.bill, { mocap: j.mocap }), ethan: j => new EthanAnimator(j.ethan) }, SC = { anderson: 1, bill: 1.07, ethan: 1 };
  const born = (pl, j) => { const an = make[pl.who](j); const a = key(TURN, pl.from); an.teleport(V(pl.at[0], 0, pl.at[1]), (a - 180) * RAD); pl.f = { an, q: [], t: [], eyes: j[pl.who].eyePair?.map(e => V(...e)) || [.031, -.031].map(x => V(...j[pl.who].eyes).add(V(x, 0, 0))), body: { id: pl.who, dq: new Float32Array(an.rig.bones.length * 8), yaw: 0, at: [0, 0, 0], sc: SC[pl.who] } }; const v = view(a); for (let i = 0; i < 60; i++) live(pl, .04, v); };
  const live = (pl, dt, v) => { const { an, body } = pl.f, r = an.root.pos; an.want.look = V(r.x - v.f[0] * 5, 3.6, r.z - v.f[2] * 5); an.want.speed = 0;  if (dt) an.update(dt);
    const { q, t } = an.rig.deltas(pl.f.q, pl.f.t), d = body.dq; for (let i = 0; i < d.length / 8; i++) { const x = q[i * 4], y = q[i * 4 + 1], z = q[i * 4 + 2], w = q[i * 4 + 3], a = t[i * 3], b = t[i * 3 + 1], e = t[i * 3 + 2], o = i * 8; d[o] = x; d[o + 1] = y; d[o + 2] = z; d[o + 3] = w; d[o + 4] = .5 * (a * w + b * z - e * y); d[o + 5] = .5 * (-a * z + b * w + e * x); d[o + 6] = .5 * (a * y - b * x + e * w); d[o + 7] = -.5 * (a * x + b * y + e * z); }
    body.yaw = an.root.yaw; body.at = [r.x, 0, r.z]; if (an.sword) { const g = an.toWorld(an.sword.grip, V()), w = new THREE.Quaternion().setFromAxisAngle(V(0, 1, 0), an.root.yaw).multiply(an.sword.quat), e = pl.f.sword ||= { id: 'sword', dq: new Float32Array(32), yaw: 0, sc: 1.07 * .66 / .8984 }; for (let i = 0; i < 4; i++) w.toArray(e.dq, i * 8); e.at = g.toArray(); e.y = g.y; } };

  // ---- the view
  const view = yaw => { const a = yaw * RAD, b = 35.264 * RAD, s = Math.sin(a), c = Math.cos(a), sb = Math.sin(b), cb = Math.cos(b); return { r: [-c, 0, s], u: [s * sb, cb, c * sb], f: [s * cb, -sb, c * cb] }; };
  // what the box takes up on the screen: its floor, and the tops of its walls
  const span = (v, L, D, nx, nz) => { let x0 = 1e9, x1 = -1e9, y0 = 1e9, y1 = -1e9; for (const [x, y, z] of [[-L, -SLAB, 0], [0, -SLAB, 0], [-L, -SLAB, D], [0, -SLAB, D], [-L, TOP, 0], [-L * nx, TOP, 0], [0, TOP, nz], [0, TOP, D]]) { const a = x * v.r[0] + z * v.r[2], b = x * v.u[0] + y * v.u[1] + z * v.u[2]; x0 = Math.min(x0, a); x1 = Math.max(x1, a); y0 = Math.min(y0, b); y1 = Math.max(y1, b); } return [x0, x1, y0, y1]; };
  // the room that is kept for the aura beside the model, and above and below it
  const small = () => W < 500 || H < 340; // a narrow or low picture gets finer cells and a thinner aura
  const PAD = () => W < 500 ? 34 : 90, EDGE_Y = () => clamp(H * .072, 32, 58);
  const fit = (...b) => { let k = 1e9; for (let y = RANGE[0]; y <= RANGE[1]; y += 5.75) { const [x0, x1, y0, y1] = span(view(y), ...b); k = Math.min(k, (W - 2 * PAD()) / (x1 - x0), (H - 2 * EDGE_Y()) / (y1 - y0)); } return k; };
  // the box, the height of the cut, and where each place is, from p alone
  const state = () => { const i = p > .51 ? 1 : 0, u = ramp(p, ...GO[i]), at = s => smooth(ramp(u, ...STEP[s])), t = at('run'), a = PLACES[i], b = PLACES[i + 1], A0 = a.size || PLACES[0].size, B0 = b.size || A0, n = a.notch || [0, 0], box = [mix(A0[0], B0[0], t), mix(A0[2], B0[2], at('deep')), n[0] / A0[0] * (1 - t), n[1] * (1 - t)];
    const show = []; if (t > 0) show.push([b, [(1 - t) * B0[0], 0, 0]]); if (t < 1) show.push([a, [-t * B0[0], 0, 0]]); return { t, i, box, show, top: mix(LOW, TOP, u < .5 ? 1 - at('down') : at('up')), k: fit(...box) }; };

  const draw = () => {
    const D = Math.min(devicePixelRatio || 1, fine), w = Math.round(W * D), h = Math.round(H * D); if (cv.width !== w || cv.height !== h) { cv.width = w; cv.height = h; }
    const s = state(), v = view(clamp(key(TURN, p) + drag, ...RANGE)), [L, Z] = s.box, cut = s.top; v.c = [-L / 2, 0, Z / 2]; v.k = s.k * D; v.x = w / 2; const [, , y0, y1] = span(v, ...s.box).map(q => q * v.k), rise = (v.c[0] * v.u[0] + v.c[2] * v.u[2]) * v.k; v.y = h / 2 + (y0 + y1) / 2 - rise;
    const cs = 2 * Math.round((small() ? 4 : 5) * D), mx = Math.round(Math.max(0, PAD() - 24) * D), my = Math.round((EDGE_Y() - 24) * D), box = [mx, my, w - 2 * mx, h - 2 * my], flick = reduced ? 1 : flicker(time), spots = []; S.begin(v, box, cs); let ok = true; const q = (out, a, b, c_, d, col) => { for (const P of [a, b, c_, a, c_, d]) out.push(...P, ...col); }, parts = [];
    for (const [pl, o] of s.show) { if (!pl.under) { ok = false; continue; } const [l, , d] = pl.size, lo = [Math.max(-L - o[0], -l), 0, 0], hi = [Math.min(-o[0], 0), cut, Math.min(d, Z)]; if (hi[0] - lo[0] > .001) parts.push({ pl, o, lo, hi }); }
    const y = -SLAB, F = -.02, side = []; for (const { pl, o, lo, hi } of parts) { const x0 = lo[0] + o[0] - .002, x1 = hi[0] + o[0], z0 = lo[2] + o[2], z1 = hi[2] + o[2] + .002, e = .012;
      q(side, [x0, y, z0], [x0, y, z1], [x0, F, z1], [x0, F, z0], EDGE[0]); q(side, [x0, y, z1], [x1, y, z1], [x1, F, z1], [x0, F, z1], EDGE[1]);
      for (const [a, b, c0, d] of pl.solids) { const X0 = Math.max(a - e + o[0], x0), X1 = Math.min(b + o[0], x1), Z0 = Math.max(c0 + o[2], z0), Z1 = Math.min(d + e + o[2], z1), T = cut + .001; if (X1 <= X0 || Z1 <= Z0) continue; if (a + o[0] <= x0 + .004) q(side, [x0, F, Z0], [x0, F, Z1], [x0, T, Z1], [x0, T, Z0], CUT); if (d + o[2] >= z1 - .004) q(side, [X0, F, z1], [X1, F, z1], [X1, T, z1], [X0, T, z1], CUT); } }
    for (const { pl, o, lo } of parts) { const x0 = lo[0] + o[0] - .002; for (const [a, b, c, d] of pl.flat) if (a + o[0] <= x0 && b + o[0] > x0) q(side, [x0, F, c], [x0, F, d], [x0, LOW - .012, d], [x0, LOW - .012, c], WOOD); }
    const night = (pl, o) => { const f = pl.f, up = f ? stand(pl, o, s) : 0, [x, z] = pl.at, [lx, ly, lz, w] = pl.lamp, tr = pl.tree ? stand(pl, o, s, pl.tree, 1) : 0; S.light({ lamp: [x + lx, ly, z + lz, w * up * flick], face: f ? [...face(f, up), .8] : [0, 9, 0, 0], red: [x, .8, z, 6], amb: [.5, .07], tree: [-2.5, 1, 1.74, 1.1], treeFx: [time, time * .75, tr, 1.1 * (.85 + .15 * Math.sin(time * 1.3))], ...blade(f, up) }); };
    if (parts.length) night(parts.at(-1).pl, parts.at(-1).o); S.faces(side);
    for (const { pl, o, lo, hi } of parts) { night(pl, o); S.faces(pl.under, [[lo[0], -.03, lo[2]], hi], o); S.faces(pl.caps, [[lo[0] - .004, 0, lo[2]], [hi[0], 2, hi[2] + .004]], [o[0], cut - TOP, o[2]]); }
    for (const { pl, o, lo, hi } of parts) { night(pl, o); ok = S.place(pl.id, [[lo[0] + .006, -.03, lo[2]], [hi[0] - .05, cut - .015, hi[2] - .003]], o, pl.lip, pl.tree ? -2.5 * (1 - stand(pl, o, s, pl.tree, 1)) : 0) && ok;
      const f = pl.f, up = f ? stand(pl, o, s) : 0; if (up > 0) { const b = f.body, [x, z] = pl.at; S.soft([x - .02, x + .02, z - .02, z + .02], .012, pl.who === 'ethan' ? .62 : .4, .5 * up * up, .02, o); b.at[1] = -(1 - up) * 2.1; const air = [[-99, -.012, -99], [99, 99, 99]], e = f.sword, behind = e && (e.at[0] - b.at[0]) * v.f[0] + (e.at[2] - b.at[2]) * v.f[2] > 0; if (e) e.at[1] = e.y + b.at[1]; if (behind) S.body(e, air, o, 1.05 * (.94 + .06 * Math.sin(time * 9.1) * Math.sin(time * 5.3))); ok = S.body(b, air, o) && ok; eyes(f, v, o, up, D, box, cs, spots); if (e && !behind) S.body(e, air, o, 1.05 * (.94 + .06 * Math.sin(time * 9.1) * Math.sin(time * 5.3))); } else if (!f) ok = false; }
    while (spots.length < 2) spots.push([-99, -99, 1, 0]); S.end({ time, reach: key(AURA, p) * (small() ? .68 : 1), eat: small() ? 1.9 : 3, pulse: .8 + .2 * flick, spots: spots.flat(), px: Math.max(1, D * .9) });
    if (ok && !shown) shown = true; const n = s.t < .5 ? s.i : s.i + 1; if (say && n !== named) { named = n; say.textContent = PLACES[n].say; }
    return s;
  };
  // the light breathes, and once in a while it fails for a moment
  const flicker = t => { const n = Math.floor(t / 7), u = t - n * 7 - 1 - rnd(n) * 5; return (.97 + .03 * Math.sin(t * 13) * Math.sin(t * 5.1)) * (u > 0 && u < .5 ? 1 - .5 * Math.sin(Math.PI * u * 2) * (.6 + .4 * Math.cos(u * 25)) : 1); };
  const face = (f, up) => { const e = f.an.toWorld(f.an.rig.point(f.an.b.head, f.an.eyesRest, V()), V()); return [e.x, e.y - (1 - up) * 2.1, e.z]; };
  const blade = (f, up) => { if (!f?.sword) return { bladeA: [0, -99, 0], bladeB: [0, -99, 1], bladeG: [0, .09] }; const sw = f.an.sword, g = f.an.toWorld(sw.grip, V()), t = f.an.toWorld(sw.tip, V()), y = -(1 - up) * 2.1; g.lerp(t, .22); g.y += y; t.y += y; return { bladeA: g.toArray(), bladeB: t.toArray(), bladeG: [.12 * up, .09] }; };
  // two white slits that look at the reader. They go out as the head turns away, and close for a moment now and then
  const eyes = (f, v, o, up, D, box, cs, spots) => { const { an } = f, hq = new THREE.Quaternion().setFromAxisAngle(V(0, 1, 0), an.root.yaw).multiply(an.b.head.wq), X = V(1, 0, 0).applyQuaternion(hq), F = V(0, 0, 1).applyQuaternion(hq), see = smooth(ramp(-F.dot(V(...v.f)), .1, .5)) * up; if (see <= 0) return;
    const n = Math.floor(time / 5.5), u = time - n * 5.5 - 1 - rnd(n + 40) * 4, open = reduced || u < 0 || u > .17 ? 1 : Math.abs(1 - u / .085), at = f.eyes.map(e => an.toWorld(an.rig.point(an.b.head, e, V()), V()).addScaledVector(F, .006).add(V(0, -(1 - up) * 2.1, 0)));
    const sx = X.dot(V(...v.r)), sy = X.dot(V(...v.u)), wide = Math.max(.02 * v.k, Math.min(3.4 * D, .027 * v.k), 1.9 * D), P = at.map(e => { const g = [0, 1, 2].map(i => e.getComponent(i) - v.c[i] + o[i]); return [v.x + v.k * (g[0] * v.r[0] + g[2] * v.r[2]), v.y - v.k * (g[0] * v.u[0] + g[1] * v.u[1] + g[2] * v.u[2])]; });
    for (const e of at) S.eye(e.toArray(), [wide, Math.max(.35, wide * .5 * open), wide * 4.6, Math.atan2(sy, Math.abs(sx))], [see, open], o); spots.push([(P[0][0] + P[1][0]) / 2 / cs, (P[0][1] + P[1][1]) / 2 / cs, 17, see]); };
  // how far a figure is out of the floor: all the way when the walls stand and his place is well inside the box, not at all where the box would cut him
  const stand = (pl, o, s, X = pl.at[0], reach = pl.reach) => { const x = X + o[0], d = Math.min(x + s.box[0], -x); return smooth(ramp(d, reach, reach + .55)) * smooth(ramp(s.top, .8, 1.7)); };

  const order = v => { if (S.busy) return; const s = state(), far = !sorted || Math.acos(clamp(v.f[0] * sorted[0] + v.f[1] * sorted[1] + v.f[2] * sorted[2], -1, 1)) > .012, ids = [], bodies = []; for (const [pl, o] of s.show) { const g = S.sets.get(pl.id); if (g && (far || !g.f)) ids.push(pl.id); if (pl.f && S.sets.get(pl.who) && (tick % 2 === 0 || !S.sets.get(pl.who).f) && stand(pl, o, s) > 0) bodies.push(pl.f.body, ...pl.f.sword ? [pl.f.sword] : []); }
    fresh = ids.length > 0 || bodies.some(b => !S.sets.get(b.id)?.f); if (S.sort(v.f, ids, bodies) && ids.length) sorted = v.f; };
  const frame = now => { raf = 0; if (dead || !on) return; const dt = Math.min(.05, (now - last) / 1000 || .016); if (!dirty && now - last < 30) { again(); return; } if (dirty) { slow = slow * .95 + (now - last > 25 && now - last < 200 ? .05 : 0); if (slow > .6 && fine > 1) { fine -= .5; slow = 0; } } last = now; tick++; if (!reduced) time = now / 1000; drag += (dragTo - drag) * (1 - Math.exp(-dt * 14));
    if (PLACES[0].under && W) { const v = view(clamp(key(TURN, p) + drag, ...RANGE)); if (!reduced) { const s = state(); for (const [pl, o] of s.show) if (pl.f && stand(pl, o, s) > 0) live(pl, dt, v); } order(v); draw(); dirty = Math.abs(dragTo - drag) > .05; } if (!reduced || !shown || dirty) again(); };
  const again = () => { if (!raf && on && !dead) raf = requestAnimationFrame(frame); }, wake = () => { dirty = true; again(); }; S.onsort = () => { if (fresh) wake(); };
  new ResizeObserver(() => { W = cv.clientWidth; H = cv.clientHeight; wake(); }).observe(cv); W = cv.clientWidth; H = cv.clientHeight;

  // ---- a sideways drag turns the box a little further; up and down stays with the page
  let from = null; if (!reduced) { stage.style.cursor = 'grab'; stage.addEventListener('pointerdown', e => { if (e.button) return; from = [e.clientX, dragTo]; try { stage.setPointerCapture(e.pointerId); } catch { /* gone already */ } stage.style.cursor = 'grabbing'; });
    stage.addEventListener('pointermove', e => { if (!from) return; const y = key(TURN, p); dragTo = clamp(from[1] - (e.clientX - from[0]) * .12, RANGE[0] - y, RANGE[1] - y); wake(); }); for (const t of ['pointerup', 'pointercancel', 'lostpointercapture']) stage.addEventListener(t, () => { from = null; stage.style.cursor = 'grab'; }); }
  track(stage.closest('figure'), q => { if (reduced) q = 0; if (q !== p) { p = q; if (!from) dragTo *= .9; } wake(); }, { from: [0, 0], to: [1, 1], rest: 0 });

  const rigs = fetch(A('rigs.json')).then(r => r.json());
  const bring = async pl => { const [g, j] = await Promise.all([S.load(pl.id, A(`iso-${pl.id}.bin`)), rigs, S.load(pl.who, A(`${pl.who}-s.bin`)), pl.who === 'bill' && S.load('sword', A('sword.bin'))]); if (dead) return; solid(pl, g.head); born(pl, j); sorted = null; wake(); };
  await bring(PLACES[0]); bring(PLACES[1]).then(() => bring(PLACES[2])).catch(e => { console.warn('room', e); if (!dead) stage.dataset.state = 'failed'; });
  cv.addEventListener('webglcontextlost', e => { e.preventDefault(); dead = true; stage.dataset.state = 'failed'; });
  return { play(x) { on = x; last = performance.now(); if (x) wake(); }, drawn: () => shown, _at: () => ({ p, S }) };
}
