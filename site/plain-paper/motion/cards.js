// Figures 9 and 10. The figure is a window that stays where it is, and the scroll draws the view behind it back: from the jet ski and the ball to the goal and the stadium, and from the clearing up to the mountains and the sky.
// A view is [left, top, size] in fractions of the picture. Each one starts close and ends on the whole picture, exactly as it is without the script, a little after the figure passes the middle of the screen.
import { track, reduced } from '../scroll.js';
const VIEWS = { rocketwake: [.235, .19, .54], everwild: [.2, .37, .6] };
if (!reduced) for (const [name, [x, y, size]] of Object.entries(VIEWS)) {
  const img = document.querySelector(`.two img[src*="${name}"]`), box = img?.parentElement; if (!box) continue; box.classList.add('view');
  // the size grows by equal ratios, so the camera seems to move back at an even speed; the corner keeps pace with the size, so one point of the picture stays still all the way
  track(box, p => { const s = size ** (1 - p * p * (3 - 2 * p)), t = (1 - s) / (1 - size); img.style.transform = p === 1 ? '' : `scale(${1 / s}) translate(${-x * t * 100}%, ${-y * t * 100}%)`; }, { from: [1, .3], to: [.42, .5] });
}
