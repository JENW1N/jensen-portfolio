// The 42 numbers. As the list comes up the window, the red line goes along it like a finger, 12, 14, 18, and stops under the problem that is open below.
// It gets there before the entry is up for reading, and from then on the line is the button's own. The first choice anyone makes ends it for good.
import { track, reduced, clamp, mix, ramp, smooth } from '../scroll.js';
const idx = document.getElementById('idx'), nums = idx ? [...idx.querySelectorAll('button[data-n]')] : [], end = nums.findIndex(b => b.classList.contains('on'));
// a link straight to one problem is a choice already made
if (end > 0 && !reduced && !document.querySelector('.pr:target')) {
  const line = document.createElement('span'); line.className = 'finger'; line.setAttribute('aria-hidden', 'true'); idx.append(line);
  const put = raw => { const p = clamp(raw); idx.classList.toggle('seeking', p < 1); if (p === 1) return;
    const o = idx.getBoundingClientRect(), u = p * end, i = Math.floor(u), t = smooth(ramp(u - i, .25, .75)), a = nums[i].getBoundingClientRect(), b = nums[i + 1].getBoundingClientRect(); let l, r, on = a;
    if (Math.abs(a.top - b.top) < 4) { l = mix(a.left, b.left, t); r = mix(a.right, b.right, t); }
    else if (t < .5) { l = mix(a.left, a.right, t * 2); r = a.right; } else { on = b; l = b.left; r = mix(b.left, b.right, t * 2 - 1); } // the end of a row: it runs out on the right and in again on the left
    line.style.transform = `translate(${l - o.left}px,${on.bottom - o.top - 2}px) scaleX(${r - l})`; };
  const t = track(idx, put, { from: [.94, 0], to: [.76, 1] }), size = new ResizeObserver(() => t.poke()), open = new MutationObserver(() => { t.stop(); size.disconnect(); open.disconnect(); line.remove(); idx.classList.remove('seeking'); });
  size.observe(idx); document.fonts.ready.then(() => t.poke()); nums.forEach(b => open.observe(b, { attributes: true, attributeFilter: ['class'] }));
}
