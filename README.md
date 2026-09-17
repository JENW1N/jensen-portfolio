# Jensen Kohlmeyer — selected work

A static portfolio with a dotted identity, interactive point-cloud project sculptures, and a source-backed mathematical work index. The former command-line interface has been removed.

## Local use

Run `python3 -m http.server 8766` in this directory. Open `http://localhost:8766`.

Navigation preserves `?tab=about`, `?tab=math`, `?tab=projects`, and `?tab=games`. Mathematics also accepts `&group=green` or `&group=erdos`. Add `&still=1` for an initially paused preview.

## Interaction

Project sculptures slowly rotate. Aurora and Rocket Wake gently turn around a composed three-quarter view; dragging still allows a full inspection. Their surface normals and depth coverage keep nearer parts clear of geometry behind them. Drag horizontally to turn, or focus a sculpture and use arrow keys. A press or Enter sends an elastic ripple through the simpler sculptures. Aurora, Rocket Wake, and mathematical diagrams use light pulses to preserve their geometry. The name retains its spring-based drag behavior. Motion pauses offscreen, in background tabs, or through the page's Pause motion control. Reduced-motion preferences default to paused; visitors can explicitly resume.

The layouts adapt to mobile widths. Vertical touch scrolling remains available on sculptures; horizontal dragging rotates them. Native tabs, disclosure controls, selects, ranges, keyboard focus, text explanations, and live calculation readouts accompany the canvases.

## Source map

- `app.js`: content, navigation, expandable mathematics and controls.
- `math-content.js`: thirteen manuscript summaries, scope, attribution and paper links.
- `math-data.js`: exact finite-example inputs and certificate output.
- `math-models.js`: mathematical diagrams and live calculations.
- `project-models.js`: deterministic resistor, voxel, reference-derived robot arm, game ball, and wake geometry.
- `project-mesh-data.js`: packed surface samples and depth mesh from Rocket Wake’s deployed jet-ski asset.
- `point-renderer.js`: WebGL2 point rendering with invisible depth surfaces; the canvas renderer remains a fallback.
- `dot-scenes.js`: rendering, camera interaction, motion and lifecycle management.
- `wordmark.js`, `identity-motion.js`: dotted name and interaction.
- `papers/`: supplied manuscripts, E96 Lean source, and reproducible finite-instance certificate.
- `base.css`, `styles.css`: layout, color, type and responsive states.

## Project model fidelity

Aurora follows the supplied product photograph: a bare-wrist articulated arm, a detached triangular claw, and a detached oval paddle. Side plates, servo housings, wrist flange, fasteners, and cables are reconstructed from the photograph and the Aurora site reference. This is a visual reconstruction, not recovered CAD or a dimensionally certified mechanism.

Rocket Wake uses 24,688 surface samples from the [game’s deployed jet-ski mesh](https://rocketwake.io/models/jetski/model.glb), colored from its [diffuse texture](https://rocketwake.io/models/jetski/diffuse.jpg). The geometry retains the original proportions and UV mapping, with only a uniform scale, axis rotation, and display translation. The invisible 84,282-triangle mesh provides depth occlusion. Position packing introduces at most 1/8192 display units of coordinate error. The hull, seat, mirrors, handlebars, and graphics come from the asset. The ball reproduces the default game texture’s flowing green, red, and blue bands, fine seams, and tricolor emblems; its size and placement are composed for this portfolio card. The wake is illustrative.

## Mathematical fidelity

General results are attributed to the manuscripts. This portfolio does not imply independent acceptance or a fresh replay of their Lean developments. Each visual states whether it is the construction, a finite ingredient, or a combinatorial schematic. Finite computations were checked independently against the supplied sources.

The E96 example uses epsilon 10^-10, eight seeds and 256 subset rotations. `python3 papers/verify_erdos96.py` regenerates its data with exact rational arithmetic and certified square-root enclosures. The certificate establishes a finite 2,048-vertex strictly convex instance and 1,024 selected unit pairs using the manuscript's support lemma; it does not prove the asymptotic theorem. True-scale dots necessarily merge on screen; coordinate and angle lenses disclose their magnification.

The small E944 graph illustrates punctured colorings and is explicitly **not** an edge-resilient witness. Green 47 concerns exact containment, Green 51 the one-half-density regime, and Green 40 radius two. Each entry records its own remaining scope limits.

## Static hosting

Run `python3 prepare-static.py` to copy the public files into `dist/`. `.openai/hosting.json` binds the existing private Sites preview. Keep the static output matched to the root source when publishing.

Google Fonts provides Space Grotesk and IBM Plex Mono, with system fallbacks.
