// Figure 2: the 13 by 15 grid. The page passes over its 195 points in reading order and puts a mark on 114 of them; then the example is drawn in red: the 115th mark, its three rows, its four columns.
// It only moves what paper.js has already drawn, so without this file, or with reduced motion, the figure is simply complete. The first click or key ends it, and the grid is the reader's.
import { track, clamp, mix, ramp, out, reduced } from '../scroll.js';
const svg = document.querySelector('#fig-grid svg');
if (svg && !reduced && document.activeElement !== svg) { // in use already: leave it alone
  const N = 13 * 15, PRESS = 5, all = (s, r = svg) => [...r.querySelectorAll(s)], at = (c, k) => +c.getAttribute(k), set = (c, k, v) => c.getAttribute(k) !== v && c.setAttribute(k, v);
  // a mark is pressed on while the page passes the next few points
  const dots = all('.dots circle').map(c => [c, (at(c, 'cy') - 20) / 40 * 15 + (at(c, 'cx') - 20) / 40, at(c, 'r')]);
  const marks = p => { for (const [c, i, r] of dots) set(c, 'r', (r * out(clamp((p * (N + PRESS) - i) / PRESS))).toFixed(2)); };
  // the example is one stroke of even speed, so a long line takes more scrolling than a short one. A meeting turns red when the column reaches it.
  const put = svg.querySelector('.put circle'), R = put && at(put, 'r'), RING = 160; let len = RING;
  const lines = all('.bad path').map(e => { const o = { e, from: len, L: e.getTotalLength() }; len += o.L; return o; }), cols = lines.filter(o => o.e.getAttribute('d').includes('V'));
  const meet = all('.dots .in').map(c => { const o = cols.find(o => o.e.getPointAtLength(0).x === at(c, 'cx')); return [c, o.from + at(c, 'cy') - o.e.getPointAtLength(0).y]; });
  const example = p => { const s = p * len; if (put) set(put, 'r', (R * out(clamp(s / RING))).toFixed(2));
    for (const { e, from, L } of lines) { const d = clamp(s - from, 0, L); e.style.visibility = d > 0 ? '' : 'hidden'; e.style.strokeDasharray = d < L ? `${d.toFixed(1)} ${L + 9}` : ''; }
    for (const [c, k] of meet) c.classList.toggle('in', p === 1 || s > k); };
  // y is where the grid's top edge is in the window. The marks go down as their rows come in at the bottom; the red begins when the last row is in, or once the marks have had
  // their share of the way on a tall narrow screen, and is finished just before the figure and its caption are in the middle, or with the top row still in sight if the window is too short for both.
  const fig = svg.closest('figure'); let h, f; const size = () => { h = svg.getBoundingClientRect().height; f = fig.offsetHeight; }; size();
  const run = track(svg, p => { const H = innerHeight, y = H - p * (H + h), a = .9 * H, c = Math.max((H - f) / 2, .06 * H) + .02 * H, b = clamp(.98 * H - h, mix(c, a, .25), mix(c, a, .4)); marks(ramp(y, a, b)); example(ramp(y, b, c)); }, { pad: 600, start: 0, soft: .3 });
  const eye = new ResizeObserver(() => { size(); run.poke(); }); eye.observe(fig);
  // before paper.js answers a click or a key, everything is put in its final place
  const over = () => { run.stop(); eye.disconnect(); marks(1); example(1); svg.removeEventListener('click', over, true); svg.removeEventListener('keydown', key, true); };
  const key = e => /^(Arrow|Enter$| $)/.test(e.key) && over();
  svg.addEventListener('click', over, true); svg.addEventListener('keydown', key, true);
}
