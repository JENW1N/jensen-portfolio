// One loop for everything that follows the scroll. It runs only while something it moves is on screen and has not yet settled.
//   track(el, fn, { from: [1, 1], to: [0, 0], soft: .09, rest: 1, pad: 200 })
// from / to are [viewport, element] pairs as fractions: [1, 0] is "the element's top is at the bottom of the window", [0, 1] is "its bottom is at the top of the window",
// [.5, .5] is "middle on middle". fn(p, { v, el }) gets progress 0..1 between the two, smoothed over `soft` seconds, and v, the scroll speed in window heights per second.
// Measure something that you do not transform: track the figure and move what is inside it.
// `start` is where p begins when the element first comes into view (in something that opens, say); without it p begins wherever the scroll already is.
// With reduced motion fn is called once with `rest` and never again. track() returns { stop, poke, get p }.
export const reduced = matchMedia('(prefers-reduced-motion: reduce)').matches;
export const clamp = (x, a = 0, b = 1) => x < a ? a : x > b ? b : x, mix = (a, b, t) => a + (b - a) * t, ramp = (x, a, b) => clamp((x - a) / (b - a)), smooth = t => t * t * (3 - 2 * t), out = t => 1 - (1 - t) ** 3;
const all = new Map(), live = new Set(); let on = false, last = 0, y0 = scrollY, v = 0;
const aim = o => { const r = o.el.getBoundingClientRect(), H = innerHeight, a = r.top + r.height * o.from[1] - H * o.from[0], b = r.top + r.height * o.to[1] - H * o.to[0]; return a === b ? 0 : clamp(a / (a - b)); };
const step = now => { const dt = Math.min(.05, Math.max(0, now - last) / 1000 || .016); last = now; const raw = (scrollY - y0) / innerHeight / dt; y0 = scrollY; v += (raw - v) * (1 - Math.exp(-dt / .08)); if (Math.abs(v) < .002) v = 0; let busy = v !== 0;
  const goals = [...live].map(o => [o, aim(o)]); for (const [o, g] of goals) { const p = o.p === null ? g : Math.abs(g - o.p) < .0004 ? g : o.p + (g - o.p) * (1 - Math.exp(-dt / o.soft)); if (p !== g) busy = true; if (p !== o.p || v !== o.v) { o.p = p; o.v = v; o.fn(p, { v, el: o.el }); } }
  if (busy) requestAnimationFrame(step); else on = false; };
const wake = () => { if (on || !live.size) return; on = true; last = performance.now(); requestAnimationFrame(step); };
const eye = new Map(), watch = pad => { if (!eye.has(pad)) eye.set(pad, new IntersectionObserver(es => { for (const e of es) for (const o of all.get(e.target) || []) if (o.pad === pad) { if (e.isIntersecting) live.add(o); else if (live.delete(o)) { const g = aim(o); if (g !== o.p) { o.p = g; o.fn(g, { v: 0, el: o.el }); } } } wake(); }, { rootMargin: `${pad}px 0px` })); return eye.get(pad); };
export function track(el, fn, { from = [1, 0], to = [0, 1], soft = .09, rest = 1, pad = 200, start = null } = {}) {
  if (!el) return { stop() {}, poke() {}, p: rest }; if (reduced) { fn(rest, { v: 0, el }); return { stop() {}, poke() { fn(rest, { v: 0, el }); }, p: rest }; }
  const o = { el, fn, from, to, soft, pad, start, p: start, v: 0 }; if (!all.has(el)) all.set(el, new Set()); all.get(el).add(o); watch(pad).observe(el);
  return { stop() { live.delete(o); all.get(el).delete(o); }, poke() { if (start === null) o.p = null; wake(); }, get p() { return o.p ?? 0; } };
}
addEventListener('scroll', wake, { passive: true }); addEventListener('resize', wake);
