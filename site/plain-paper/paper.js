// Plain Paper. The text is the page; this file wakes the figures when they come near, opens entries in place, and marks where you are in the contents.
import './place.js'; // a phone that is turned or unfolded keeps its place
const $ = (s, r = document) => r.querySelector(s), $$ = (s, r = document) => [...r.querySelectorAll(s)], reduced = matchMedia('(prefers-reduced-motion: reduce)').matches;
const figs = {}; window.figs = figs;

// ---------------------------------------------------------------- opening things
const jump = (el, block = 'start') => el.scrollIntoView({ behavior: 'instant', block });
function rest(btn, open) { const box = document.getElementById(btn.getAttribute('aria-controls')); const t = $('.say', btn) || btn; btn.dataset.more ||= t.textContent; btn.setAttribute('aria-expanded', open); t.textContent = open ? btn.dataset.less : btn.dataset.more; box.hidden = !open; }
$$('.more .mr').forEach(b => b.addEventListener('click', () => { const open = b.getAttribute('aria-expanded') !== 'true', y = b.getBoundingClientRect().top; rest(b, open); if (open) scrollBy({ top: b.nextElementSibling.getBoundingClientRect().top - y, behavior: 'instant' }); else jump(b, 'center'); }));
const idx = $('#idx'), entries = $$('.pr'), nums = $$('button[data-n]', idx), every = $('#all42'), one = $('#one42'), FIRST = '156'; let showing = null, last = FIRST;
// a long formula in a narrow column is set smaller, never cut
const fit = (root = document) => $$('math[display=block]', root).forEach(m => { const w = m.parentElement.clientWidth; if (!w) return; m.style.fontSize = ''; const k = w / m.scrollWidth; if (k < .995) m.style.fontSize = Math.max(.6, 1.08 * k * .985) + 'em'; });
function show(n) { if (every.getAttribute('aria-expanded') === 'true') { $('#e' + n).scrollIntoView({ behavior: reduced ? 'auto' : 'smooth', block: 'start' }); return; }
  showing = showing === n ? null : n; if (showing) last = n; entries.forEach(e => e.hidden = e.id !== 'e' + showing); nums.forEach(b => { const on = b.dataset.n === String(showing); b.classList.toggle('on', on); b.setAttribute('aria-expanded', on); }); fit($('#problems')); }
function all(open) { every.setAttribute('aria-expanded', open); every.textContent = open ? 'Show one at a time' : 'Read all 42'; one.hidden = !open; showing = null; if (!open) { show(last); return; } entries.forEach(e => e.hidden = false); nums.forEach(b => { b.classList.remove('on'); b.setAttribute('aria-expanded', true); }); fit($('#problems')); }
every.addEventListener('click', () => { all(every.getAttribute('aria-expanded') !== 'true'); jump(idx, 'nearest'); }); one.addEventListener('click', () => { all(false); every.focus({ preventScroll: true }); jump(idx, 'center'); });
idx.addEventListener('click', e => { const b = e.target.closest('[data-n]'); if (b) show(b.dataset.n); });
idx.addEventListener('keydown', e => { const d = { ArrowRight: 1, ArrowLeft: -1 }[e.key], i = nums.indexOf(document.activeElement); if (d && i >= 0) { e.preventDefault(); nums[(i + d + nums.length) % nums.length].focus(); } });
function go() { const id = decodeURIComponent(location.hash.slice(1)); if (!id) return; const el = document.getElementById(id); if (!el) return; if (el.matches('details')) el.open = true; if (el.matches('.pr') && el.hidden) show(id.slice(1)); const r = el.closest('.rest'); if (r?.hidden) rest($(`[aria-controls="${r.id}"]`), true); el.scrollIntoView(); }
addEventListener('hashchange', go); addEventListener('click', e => { const a = e.target.closest?.('a[href^="#t"]'); if (a && a.hash === location.hash) setTimeout(go); }); if (location.hash) go(); if (!showing) show(FIRST);
// paper gets the short form (paper.css): every theorem with its authors and links, the 42 as numbers
let was = null; addEventListener('beforeprint', () => { was = $$('details').filter(d => !d.open); was.forEach(d => d.open = true); }); addEventListener('afterprint', () => { was?.forEach(d => d.open = false); was = null; });
$$('details').forEach(d => d.addEventListener('toggle', () => d.open && fit(d))); document.fonts.ready.then(() => fit()); { let w = innerWidth; addEventListener('resize', () => { if (innerWidth !== w) { w = innerWidth; fit(); } }); }

// ---------------------------------------------------------------- the contents: where you are is set in ink
const items = $$('.toc a').map(a => [a, $(a.getAttribute('href'))]); let here = null;
function mark() { const y = innerHeight * .38; let k = 0; items.forEach(([, s], i) => { if (s.getBoundingClientRect().top <= y) k = i; }); if (innerHeight + scrollY >= document.documentElement.scrollHeight - 4) k = items.length - 1; if (k === here) return; here = k; items.forEach(([a], i) => i === k ? a.setAttribute('aria-current', 'true') : a.removeAttribute('aria-current')); }
addEventListener('scroll', mark, { passive: true }); addEventListener('resize', mark); mark();

// ---------------------------------------------------------------- Figure 2: the 13 by 15 grid
{ const svg = $('#fig-grid svg'), say = $('#grid-say'), bad = $('.bad', svg), put = $('.put', svg), NS = 'http://www.w3.org/2000/svg', on = new Set($$('.dots circle', svg).map(c => [(c.getAttribute('cy') - 20) / 40, (c.getAttribute('cx') - 20) / 40].join())), has = (r, c) => on.has(r + ',' + c); let cur = [6, 7], n = 0, was = '';
  const mk = (t, a, p) => { const e = document.createElementNS(NS, t); for (const k in a) e.setAttribute(k, a[k]); p.append(e); return e; }, W = ['no', 'one', 'two', 'three', 'four', 'five', 'six', 'seven', 'eight', 'nine', 'ten'];
  // every set of three rows through (r, c) that shares four columns once the point is marked
  const breaks = (r, c) => { const out = []; for (let a = 0; a < 13; a++) for (let b = a + 1; b < 13; b++) { if (a === r || b === r || !has(a, c) || !has(b, c)) continue; const cs = [c]; for (let k = 0; k < 15; k++) if (k !== c && has(r, k) && has(a, k) && has(b, k)) cs.push(k); if (cs.length >= 4) out.push([[r, a, b].sort((x, y) => x - y), cs.slice(0, 4).sort((x, y) => x - y)]); } return out; };
  const at = e => { const p = new DOMPoint(e.clientX, e.clientY).matrixTransform(svg.getScreenCTM().inverse()); return [Math.max(0, Math.min(12, Math.round((p.y - 20) / 40))), Math.max(0, Math.min(14, Math.round((p.x - 20) / 40)))]; };
  const test = ([r, c]) => { if (has(r, c)) { say.textContent = 'That point is already marked. Try an empty one.'; return; } bad.replaceChildren(); put.replaceChildren(); $$('.in', svg).forEach(x => x.classList.remove('in')); const B = breaks(r, c); n = was === r + ',' + c ? (n + 1) % B.length : 0; was = r + ',' + c; const [R, K] = B[n], xs = K.map(k => k * 40 + 20), ys = R.map(k => k * 40 + 20);
    ys.forEach(y => mk('path', { d: `M${xs[0]} ${y}H${xs[3]}` }, bad)); xs.forEach(x => mk('path', { d: `M${x} ${ys[0]}V${ys[2]}` }, bad)); $$('.dots circle', svg).forEach(o => { if (xs.includes(+o.getAttribute('cx')) && ys.includes(+o.getAttribute('cy'))) o.classList.add('in'); }); mk('circle', { cx: c * 40 + 20, cy: r * 40 + 20, r: 11 }, put);
    say.textContent = `Rows ${R.map(x => x + 1).join(', ')} and columns ${K.map(x => x + 1).join(', ')} now meet only in marks. This point completes ${B.length > 10 ? B.length : W[B.length]} such sets${B.length > 1 ? `; ${matchMedia('(pointer:coarse)').matches ? 'tap' : 'click'} it again for the next` : ''}.`; };
  let ghost = null; const hover = p => { if (ghost) { ghost.remove(); ghost = null; } if (p && !has(...p) && was !== p.join()) ghost = mk('circle', { cx: p[1] * 40 + 20, cy: p[0] * 40 + 20, r: 10, class: 'gh' }, svg); };
  svg.addEventListener('pointermove', e => e.pointerType === 'mouse' && hover(at(e))); svg.addEventListener('pointerleave', () => hover(null)); svg.addEventListener('click', e => { cur = at(e); test(cur); hover(null); });
  svg.addEventListener('keydown', e => { const d = { ArrowUp: [-1, 0], ArrowDown: [1, 0], ArrowLeft: [0, -1], ArrowRight: [0, 1] }[e.key]; if (d) { e.preventDefault(); cur = [(cur[0] + d[0] + 13) % 13, (cur[1] + d[1] + 15) % 15]; hover(cur); if (has(...cur)) { ghost = mk('circle', { cx: cur[1] * 40 + 20, cy: cur[0] * 40 + 20, r: 14, class: 'gh' }, svg); } } else if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); test(cur); } });
  figs.grid = { test }; test([6, 7].every(Number.isInteger) && !has(6, 6) ? [6, 6] : [6, 9]); }

// ---------------------------------------------------------------- the heavy figures, each when it comes near
// Figure 11's line works from the first moment; a request made early is built when the board arrives. It builds only what it fully understands.
let board = null, asked = '';
const kind = t => { const w = t.toLowerCase().match(/[a-z0-9-]+/g) || [], C = ['red', 'green', 'blue', 'yellow', 'white'], S = { count: /^(count|counter|counts|counting|digit)$/, night: /^(night|nightlight|dark|dusk)$/, blink: /^(blink|blinks|blinking|blinky|flash|flashes|flashing)$/ }, SMALL = /^(a|an|the|me|my|to|in|on|at|up|it|for|and|please|build|make|turn|show|one|single|light|led|lamp|when|its|it-s|is)$/;
  const col = w.filter(x => C.includes(x)), kinds = Object.keys(S).filter(k => w.some(x => S[k].test(x))), k = kinds[0] || 'steady', own = { count: /^(nine|9|from|zero|0|digits|numbers|number)$/, blink: /^(slow|slowly|fast|quick|quickly)$/ }[k];
  if (!w.length || kinds.length > 1 || new Set(col).size > 1 || k === 'count' && (col.length || w.some(x => /^(light|led|lamp)$/.test(x))) || k === 'steady' && !w.some(x => /^(light|led|lamp)$/.test(x))) return null; return w.every(x => C.includes(x) || S[k]?.test(x) || SMALL.test(x) || own?.test(x)) ? k : null; };
// The line and the caption say what the board shows. The scroll changes that too, and the line follows it, unless you are writing in it.
{ const f = $('#ohm-form'), inp = $('#ohm-in'), cap = $('#fig-ohm figcaption'), why = { blink: 'The light blinks because a 555 charges and drains a capacitor.', count: 'The 555 ticks, and the CD4026 counts the ticks and drives the digit.', night: 'The photoresistor sees the room darken, and the LM358 turns the light on.', steady: 'The resistor holds the current to what the LED can take.' }; let line = inp.value;
  const tell = k => { cap.innerHTML = `<b>Figure 11.</b> The board runs on Ohmlet’s own solver. ${why[k]}`; };
  const run = t => { inp.value = line = t; const k = kind(t); if (!k) { cap.innerHTML = '<b>Figure 11.</b> This figure knows one light, blinking or steady, a night light, and counting to nine, so the board has not changed. <a href="https://ohmlet.io/" target="_blank" rel="noopener">Ohmlet</a> itself takes any request.'; return; } asked = t; if (!board) { cap.innerHTML = '<b>Figure 11.</b> The board is loading and will be built from the line above.'; return; } board.build(t); tell(k); };
  f.addEventListener('submit', e => { e.preventDefault(); run(inp.value); inp.blur(); }); $$('.try button', f).forEach(b => b.addEventListener('click', () => run(b.textContent))); figs.kind = kind;
  $('[data-fig=ohm]').addEventListener('drawn', () => board.watch((k, text) => { tell(k); if (inp.value === line && document.activeElement !== inp) inp.value = line = text; })); }
const LOAD = {
  pile: async st => (await import('./stack.js')).pile(st, { reduced }), report: async st => (await import('./stack.js')).report(st, { reduced }),
  wake: async st => (await import('./wake.js')).wake(st, { reduced }), island: async st => (await import('./island.js')).island(st, { reduced }),
  queens: async st => (await import('./motion/chess.js')).queens(st, { reduced, say: $('#queens-say') }),
  rally: async st => (await import('./arms.js')).rally(st, { reduced, say: $('#rally-say'), button: $('#rally-play') }),
  hands: async st => (await import('./arms.js')).hands(st, { reduced, say: $('#hands-say') }),
  parts: async st => (await import('./assembly.js')).assembly(st),
  plaque: async st => (await import('./plaque.js')).plaque(st, { reduced }),
  medal: async st => (await import('./medal.js')).medal(st, { reduced }),
  ohm: async st => { const o = await (await import('./counter.js')).counter(st, { reduced }); board = o; if (asked) o.build(asked); return o; },
  room: async st => (await import('./room.js')).room(st, { reduced, say: $('#room-say') }),
  game: async st => (await import('./host.js')).game(st, { reduced, bar: $('#game-run'), stop: $('#game-stop'), say: $('#game-say') }) };
// a still picture holds each place until the live one has drawn; without WebGL the still stays and the controls do not appear
const gl = (() => { try { return !!document.createElement('canvas').getContext('webgl2'); } catch { return false; } })();
const near = new IntersectionObserver(es => es.forEach(e => { if (!e.isIntersecting) return; const st = e.target, k = st.dataset.fig; near.unobserve(st); st.dataset.state = 'loading'; LOAD[k](st).then(f => { figs[k] = f; seen.observe(st); let n = 0, on = 0; const look = () => { if (st.dataset.live) { n++; if (f.drawn ? f.drawn() : n > 2) { st.dataset.state = 'ready'; st.dispatchEvent(new Event('drawn')); return; } if (!on) on = performance.now(); else if (performance.now() - on > 40000) st.dataset.state = 'failed'; } requestAnimationFrame(look); }; look(); }).catch(err => { st.dataset.state = 'failed'; console.warn(k, err); }); }), { rootMargin: '500px 0px' });
const seen = new IntersectionObserver(es => es.forEach(e => { if (e.isIntersecting) e.target.dataset.live = 1; else delete e.target.dataset.live; figs[e.target.dataset.fig]?.play(e.isIntersecting); }), { rootMargin: '40px 0px' });
const begin = () => $$('[data-fig]').forEach(s => { if (gl) near.observe(s); else s.dataset.state = 'failed'; }); document.fonts.ready.then(() => requestAnimationFrame(() => setTimeout(begin, 0)));
document.addEventListener('visibilitychange', () => { for (const k in figs) if (figs[k].play) { const s = $(`[data-fig="${k}"]`), r = s?.getBoundingClientRect(); if (s) figs[k].play(!document.hidden && r.bottom > 0 && r.top < innerHeight); } });

// figure 11: the caption names the keys while the keyboard is in use, and the pointer while it is not
for (const f of [$('#game-run')].map(e => e?.closest('figure'))) if (f) {
  addEventListener('keydown', e => { if (/^(Arrow|Enter$| $)/.test(e.key) && (f.contains(document.activeElement) || f.querySelector('.stage.live'))) f.classList.add('keys'); });
  for (const t of ['pointermove', 'pointerdown']) f.addEventListener(t, () => f.classList.remove('keys'), { passive: true });
}

// ---------------------------------------------------------------- what follows the scroll: one small file for each piece, and a piece that fails leaves the page as it was
for (const f of ['type', 'grid', 'photos', 'cards', 'more', 'ledger']) import(`./motion/${f}.js`).catch(err => console.warn('motion', f, err));
