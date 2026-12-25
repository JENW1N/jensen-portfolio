// The button that holds the rest of the theorems says how much more there is: it is a short MORE at the bottom of the window and stretches as the page brings it up.
// It is one line of fixed height, so nothing around it moves. Without this file, or with reduced motion, it is a plain MORE.
import { track, clamp, smooth, reduced } from '../scroll.js';
const mo = document.querySelector('.mr.big .mo');
if (mo && !reduced) document.fonts.ready.then(() => {
  const plan = [['M', 0], ['O', 7], ['R', 4], ['E', 10]], grow = []; mo.textContent = '';
  for (const [c, n] of plan) for (let i = 0; i <= n; i++) { const b = document.createElement('i'); const g = document.createElement('i'); g.textContent = c; b.append(g); mo.append(b); if (i) grow.push([b, c, i / n, g]); }
  // the three letters stretch together, the last ones latest
  grow.sort((a, b) => a[2] - b[2]); let w = {}; const size = () => { const em = parseFloat(getComputedStyle(mo).fontSize); for (const [b, c] of grow) { if (w[c]) continue; b.style.width = 'auto'; w[c] = b.getBoundingClientRect().width / em; } }; size();
  // never wider than the line has room for
  let room = 0; const fit = () => { const btn = mo.parentElement, em = parseFloat(getComputedStyle(mo).fontSize), say = btn.querySelector('.say').getBoundingClientRect().width, all = btn.parentElement.clientWidth; room = (all - (innerWidth <= 700 ? 0 : say + 28)) / em - base; }, base = [...mo.children].reduce((a, b) => a + (grow.some(g => g[0] === b) ? 0 : b.getBoundingClientRect().width), 0) / parseFloat(getComputedStyle(mo).fontSize); fit();
  const put = p => { let left = room; grow.forEach(([b, c, , g], i) => { left -= w[c]; const k = left < 0 ? 0 : smooth(clamp(p * (grow.length + 3) / 4 - i / 4)); b.style.width = (w[c] * k).toFixed(3) + 'em'; g.style.transform = k < 1 ? `scaleX(${k.toFixed(3)})` : ''; }); }; put(0);
  const run = track(mo.parentElement, put, { from: [.96, .5], to: [.42, .5], soft: .12 }); addEventListener('resize', () => { fit(); run.poke(); });
});
