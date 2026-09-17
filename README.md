# Jensen Kohlmeyer — personal portfolio

A green terminal-style portfolio with a dotted name, interactive particle motion, and About Me, Math, Projects, and Games sections.

## Run locally

This is a static HTML, CSS, and JavaScript site. It has no build step or package dependencies.

```sh
python3 -m http.server 8080
```

Open <http://localhost:8080>. The site opens on About Me. Section links use `?tab=about`, `?tab=math`, `?tab=projects`, and `?tab=games`.

## Files

- `index.html` — page metadata, font links, and entry point.
- `app.js` — content, section navigation, and terminal commands.
- `base.css` and `styles.css` — shared and portfolio-specific styles.
- `wordmark.js` — the dotted name’s text fallback.
- `identity-motion.js` — gentle idle motion, cursor interaction, press-and-drag pulling, and click/tap waves.
- `favicon.svg` — terminal favicon.

The dots drift and brighten subtly while idle. Pressing starts a ripple; holding and dragging pulls nearby dots, and releasing lets them spring back. Cursor interaction remains active during idle motion. There is no replay control.

The animation respects reduced-motion preferences, supports keyboard-triggered waves, and pauses when the name is offscreen or the page is hidden. Idle rendering runs at 30 frames per second, with a higher rate during interaction. Add `&still=1` to a section URL to preview the static mode.

Google Fonts supplies IBM Plex Mono and Space Grotesk; the page uses local fallback fonts when those requests are unavailable.

## Edit content

Change the links, project descriptions, and mathematical work in `app.js`. Mathematical entries describe the linked announcements or work listed in the profile; they are not a claim that every listed open problem has been solved.
