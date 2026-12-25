// Opens PongPing against the arms inside its figure.
import { track, clamp } from './scroll.js';
function mount(st, S, { p, text, socket, row, reduced, phone = () => st.clientWidth < 700 }) {
  const box = document.createElement('div'); box.style.cssText = 'position:absolute;inset:0;overflow:hidden'; st.prepend(box); let on = false, last = 0, id = 0, inst; const H = { p, time: 0 };
  const ctx = { reduced, row, get phone() { return phone(); }, get w() { return st.clientWidth; }, get h() { return st.clientHeight; }, asset: f => new URL('../assets/' + f, import.meta.url).href, socket: () => socket?.() || { x: 0, y: -40, r: 8 }, textBox: () => text?.() || { x: 0, y: 0, w: 1, h: 1 }, say() {}, wake() { if (reduced) requestAnimationFrame(() => draw(0)); }, immerse(v) { st.classList.toggle('live', v); }, sound: { on: false, ctx: null } };
  const draw = dt => { if (inst) { inst.progress?.(H.p); inst.frame?.(performance.now() / 1000, dt); } }, loop = now => { if (!on) return; id = requestAnimationFrame(loop); const dt = Math.min(.05, Math.max(0, now - last) / 1000 || .016); last = now; H.tick?.(dt); draw(reduced && !H.live ? 0 : dt); };
  let W = 0, HH = 0; new ResizeObserver(() => { const w = st.clientWidth, h = st.clientHeight; if (inst && (w !== W || h !== HH)) { W = w; HH = h; inst.resize?.(w, h); if (reduced) draw(0); } }).observe(st);
  H.ready = (async () => { await document.fonts.ready; inst = H.inst = await S.mount(box, ctx); inst.progress?.(H.p); W = ctx.w; HH = ctx.h; inst.resize?.(W, HH); })();
  H.play = v => { if (v === on || !inst) return; on = v; cancelAnimationFrame(id); if (on) { inst.enter?.(); last = performance.now(); id = requestAnimationFrame(loop); } else inst.leave?.(); }; H.draw = draw; H.ctx = ctx; return H;
}
export async function game(st, { reduced }) { const row = Object.fromEntries(['go', 'stop', 'mute', 'levels', 'say'].map(k => [k, document.getElementById('game-' + k)]));
  const H = mount(st, (await import('./pong.js')).default, { reduced, p: 0, row }); await H.ready;
  let shown = 0, left = 90; const live = () => { const g = H.inst.game; return !!g && (g.S.mode === 'game' || g.S.blend > 0 || g.S.turn < 1); };
  // at rest the picture is still, so it is drawn only until it has settled and again when the size or the scroll changes
  const f = H.inst.frame, z = H.inst.resize; H.inst.frame = (t, dt) => { if (!H.inst.game) return; if (live()) left = 4; if (left-- > 0) { shown++; f(t, dt); } }; H.inst.resize = (w, h) => { left = Math.max(left, 4); z(w, h); };
  // the scroll walks you round the table to your end, and plays the arms' recorded return as far as you have walked; from the middle of the window on it holds.
  // If this wakes when you are already most of the way, the picture keeps the still's view until you get there or it is out of sight, so the table does not swing away from you; before that the still goes at once, since two views of one table do not mix.
  const play = H.play; let q = 1, held = true, sat = 1; const sit = () => { const s = held ? 1 : q; if (s !== sat) { sat = s; H.inst.seat(s); left = Math.max(left, 3); } };
  track(st, x => { q = x; if (x === 1) held = false; sit(); }, { from: [.85, .1], to: [.5, .5] }); H.play = v => { play(v); if (!v) { held = false; sit(); } }; H.drawn = () => { const ok = shown > 8; if (ok) { held = q > .5 && q < 1; sit(); if (sat < 1) st.querySelector('.still').style.transition = 'none'; } return ok; }; return H; }
