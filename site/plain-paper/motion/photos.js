// Figure 6: the two photographs are windows. The frames stay where they are; scrolling moves the picture behind each one, and both come to rest on the whole scene just before the figure is centred.
// Left starts close on the claws and draws back until the shirt they folded comes up into the frame. Right starts low on the arm and climbs to the camera on its wrist.
// A view is [x, y, z]: x and y say which part of the picture shows, as in object-position (0 to 1, so the picture always covers its frame), z how much larger than a plain cover it is.
// With reduced motion nothing here runs, and the two <img> stay in that last crop.
import { track, mix, smooth, reduced } from '../scroll.js';
const views = [[[.62, .5, 1.45], [.3, .74, 1]], [[.62, 1, 1.42], [.3, 0, 1]]], from = [.9, 0], to = [.53, .5];
if (!reduced) document.querySelectorAll('#fig-fold > img').forEach((img, i) => {
  const [a, b] = views[i], ar = img.getAttribute('width') / img.getAttribute('height'), win = document.createElement('span'); let w = 0, h = 0, W = 0, H = 0, far = 1, t = 1;
  win.className = 'win'; win.style.setProperty('--ar', ar); img.before(win); win.append(img);
  // the picture is laid out once at its cover size (half a pixel over, against rounding); after that only its transform changes
  const put = () => { const [x, y, z] = b.map((v, k) => mix(v, a[k], far * (1 - t))); img.style.transform = `translate(${(w - W * z) * x}px,${(h - H * z) * y}px) scale(${z})`; };
  // far: in a low window the way is short, so the first view is brought nearer. The picture then never moves faster than the page does, which would look like scrolling backwards
  const size = () => { const r = win.getBoundingClientRect(); if (r.width === w && r.height === h) return; w = r.width; h = r.height; W = Math.max(w, h * ar) + .5; H = W / ar; img.style.width = W + 'px'; img.style.height = H + 'px';
    const way = innerHeight * (from[0] - to[0]) + h * to[1], pan = Math.abs((h - H * a[2]) * a[1] - (h - H) * b[1]); far = Math.min(1, .6 * way / pan); put(); };
  size(); new ResizeObserver(size).observe(win);
  track(win, p => { t = smooth(p); put(); }, { from, to });
});
