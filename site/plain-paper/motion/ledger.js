// Figure 4: the homepage of Erdős Ledger. It comes up as a drawing seen from the corner, its parts standing over the page like cards, and lies down flat as it reaches the middle.
// Only transforms move. With reduced motion, or with no script, it is simply the page.
import { track, mix, ramp, smooth, reduced } from '../scroll.js';
const L = document.querySelector('.ledger'), S = L?.querySelector('.sheet'), up = L ? [...L.querySelectorAll('[data-z]')] : [], sh = L ? [...L.querySelectorAll('.sd')] : [];
if (L && !reduced) track(L, p => {
  const t = smooth(ramp(p, .08, .92)), k = 1 - t, w = L.clientWidth;
  S.style.transform = k ? `rotateX(${(54 * k).toFixed(3)}deg) rotateZ(${(-38 * k).toFixed(3)}deg) scale(${mix(1, .74, k).toFixed(4)})` : 'none';
  // the parts land one after another, the claim last
  up.forEach((e, i) => { const q = 1 - smooth(ramp(p, .3 + i * .07, .74 + i * .07)); e.style.transform = `translateZ(${(q * e.dataset.z * w).toFixed(2)}px)`; });
  sh.forEach((e, i) => { const q = 1 - smooth(ramp(p, .37 + i * .14, .81 + i * .14)); e.style.opacity = (q * .85).toFixed(3); e.style.transform = `translate(${(-q * w * .02).toFixed(1)}px,${(q * w * .016).toFixed(1)}px)`; });
}, { from: [.92, .3], to: [.44, .5] });
