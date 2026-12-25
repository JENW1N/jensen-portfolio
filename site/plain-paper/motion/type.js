// The ruling of the page: the thin line above each row of a list is drawn from left to right as the row comes up from the bottom of the window, and undrawn on the way back.
// A line is whole by the time its row is an eighth of the way up, so only the row that is just coming in is ever unfinished. The words are never touched. Rows that are hidden are never on screen, so they are never measured.
import { track, reduced } from '../scroll.js';
const ROWS = '.used>li,.thm,.also>div', LAST = '.used>li:last-child,.thm:last-of-type,.also>div:last-child';
if (!reduced) {
  // edge 0 is the row's top, 1 its bottom: only the line's own place counts, so a theorem that opens does not change it
  const rule = (el, edge, name, st) => track(el, p => { st[edge] = p; el.style.setProperty(name, p.toFixed(4)); el.classList.toggle('ruling', Math.min(...st) < 1); }, { from: [1, edge], to: [.87, edge] });
  const lines = [...document.querySelectorAll(ROWS)].map(el => { const st = [1]; if (el.matches(LAST)) { st.push(1); rule(el, 1, '--b', st); } return rule(el, 0, '--r', st); });
  // a row can also be moved by something opening above it, without any scroll
  new ResizeObserver(() => lines[0]?.poke()).observe(document.querySelector('main'));
  // where the height cannot be animated in CSS: the same movement by hand, from wherever it is now. Links to a theorem and printing set `open` themselves and do not come through here.
  if (!CSS.supports('interpolate-size', 'allow-keywords')) for (const d of document.querySelectorAll('.thm')) { const body = d.querySelector('.body'); let run = null, open = d.open;
    d.querySelector('summary').addEventListener('click', e => { e.preventDefault(); const now = () => { const s = getComputedStyle(body); return { height: s.height, paddingBottom: s.paddingBottom, overflowY: 'clip' }; }, none = { height: '0px', paddingBottom: '0px', overflowY: 'clip' };
      open = run ? !open : !d.open; const a = run || d.open ? now() : none; run?.cancel(); d.open = true; d.classList.toggle('shut', !open);
      const me = run = body.animate([a, open ? now() : none], { duration: 340, easing: 'cubic-bezier(.25,.5,.2,1)' }); me.onfinish = () => { if (run !== me) return; run = null; if (!open) d.open = false; d.classList.remove('shut'); }; }); }
}
