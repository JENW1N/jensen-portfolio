# Jensen Kohlmeyer — selected work

A static portfolio with a dotted identity, interactive point-cloud project sculptures, and a source-backed mathematical work index. The former command-line interface has been removed.

## Local use

Run `python3 -m http.server 8766` in this directory. Open `http://localhost:8766`.

Navigation preserves `?tab=about`, `?tab=math`, `?tab=projects`, and `?tab=games`. Mathematics also accepts `&group=green` or `&group=erdos`. Add `&still=1` for an initially paused preview.

## Interaction

Project sculptures slowly rotate. Aurora, Ohmlet, and Rocket Wake gently turn around a composed three-quarter view; dragging still allows a full inspection. Their surface normals and depth coverage keep nearer parts clear of geometry behind them. Drag horizontally to turn, or focus a sculpture and use arrow keys. A click, tap, or Enter sends a gentle three-dimensional wave through the selected object. The jet ski and ball ripple independently, as do Aurora’s arm, claw, and paddle; separate objects can ripple at the same time. Decorative wake dots stay still. Wave displacement is 36% lower than the original effect. The impact attaches to a picked surface point; dots and depth surfaces share the same displacement before rotation and perspective. Each wave restores the original coordinates after 2.8 seconds. Mathematical diagrams keep their light-only pulse and fixed coordinates. The name retains its spring-based drag behavior. Idle motion pauses offscreen, in background tabs, or through the page's Pause motion control. Reduced-motion preferences default to paused. An explicit click can still launch one finite wave while idle rotation stays paused; Pause motion cancels an active wave.

The layouts adapt to mobile widths. Vertical touch scrolling remains available on sculptures; horizontal dragging rotates them. Native tabs, disclosure controls, selects, ranges, keyboard focus, text explanations, and live calculation readouts accompany the canvases.

## Source map

- `app.js`: content, navigation, expandable mathematics and controls.
- `math-content.js`: sixteen manuscript summaries, scope, attribution and paper links.
- `math-data.js`: exact finite-example inputs and certificate output.
- `math-models.js`: mathematical diagrams and live calculations.
- `project-models.js`: deterministic resistor, voxel, reference-derived robot arm, game ball, and wake geometry.
- `project-mesh-data.js`: packed surface samples and depth mesh from Rocket Wake’s deployed jet-ski asset.
- `point-renderer.js`: WebGL2 point rendering with invisible depth surfaces; the canvas renderer remains a fallback.
- `dot-waves.js`: shared object-space displacement field for GPU points, depth surfaces, and the Canvas fallback.
- `dot-scenes.js`: surface picking, rendering, camera interaction, motion and lifecycle management.
- `wordmark.js`, `identity-motion.js`: dotted name and interaction.
- `papers/`: supplied manuscripts, the Lean sources for fifteen of the sixteen entries, and reproducible finite-instance certificates.
- `base.css`, `styles.css`: layout, color, type and responsive states.

## Project model fidelity

Aurora follows the supplied product photograph and close-up photographs. The exploded composition presents a bare-wrist articulated arm, a detached camera-equipped claw, and a ping-pong paddle. The claw has short, deep triangular fingers with broad tapered top spines and open sidewalls. The four-screw horn sits at the dark moving finger’s heel, beside the camera, and shares that finger’s angle. Its upward shaft is offset to the side of the mouth. The camera board, barrel and bracket retain their reference-matched pose; the raised contact toes keep the optical ray within the shortened opening. The arm uses deep open X-braced links, transverse servo housings, a pale faceted yaw cover, and exposed electronics and cables. The paddle has a round blade and an almost flush mounting neck, with only about 3% of the blade length exposed between the shoulder and actuator collar. Geometry is reconstructed from photographs; it is not recovered CAD or a dimensionally certified mechanism.

Ohmlet shows a 1 kΩ ±5% axial resistor, with brown–black–red–gold bands, rounded shoulders, and formed tinned leads. Its analytic surface normals and depth mesh make the bands and body opaque while retaining the dot treatment.

Rocket Wake uses a low-poly simplification of the [game’s deployed jet-ski mesh](https://rocketwake.io/models/jetski/model.glb), colored by reprojecting its [original diffuse texture](https://rocketwake.io/models/jetski/diffuse.jpg). The reduced mesh has 5,958 triangles and 7,738 regularly spaced surface dots with flat facet normals. Meshoptimizer reports a geometric error below 0.5% of the original length, while overall extents change by less than 0.7%. The hull, seat, mirrors, handlebars, and graphics remain sourced from the game. The ball reproduces the default texture’s flowing three-color bands, fine seams, and emblems; its size and placement are composed for the card. The wake is illustrative.

## Mathematical fidelity

General results are attributed to the manuscripts. This portfolio does not imply independent acceptance or a fresh replay of their Lean developments. Each visual states whether it is the construction, a finite ingredient, or a combinatorial schematic. Finite computations were checked independently against the supplied sources.

Fifteen of the sixteen entries link their Lean source; only Erdős 10, which has no companion proof, does not. Each linked file was audited statically before being published: none contains a `sorry`, an added `axiom`, a `native_decide`, or an `unsafe` declaration, so nothing in them rests on native evaluation or an extra trust assumption. Each entry names the exact target its file proves, which is not always the headline problem — Erdős 272 proves the `szabo_strong` variant, Erdős 354, Erdős 14 and Erdős 1062 prove named parts, Green 51 proves the `one_half` case, and Green 40 proves `f_two_eq_one`, the radius-two case. Several files are proof bodies rather than standalone modules: a validator supplies their imports and enclosing `Bounty` namespace, so they are the submitted source, not a file that compiles on its own. That audit is static. No file was recompiled for this portfolio, so it does not confirm that a proof elaborates or that its target matches the pinned statement; the per-entry scope notes say so.

The E96 example uses epsilon 10^-10, eight seeds and 256 subset rotations. `python3 papers/verify_erdos96.py` regenerates its data with exact rational arithmetic and certified square-root enclosures. The certificate establishes a finite 2,048-vertex strictly convex instance and 1,024 selected unit pairs using the manuscript's support lemma; it does not prove the asymptotic theorem. True-scale dots necessarily merge on screen; coordinate and angle lenses disclose their magnification.

Erdős 97 follows the [joint 96/97 repository](https://github.com/Leeham06972452/erdos-96-97) at revision `0e98f5f9bdaf36007e3eb405cbefe2eda778a9b2`, with credit to Liam Kruer, Jensen Kohlmeyer, and Liam Price and the manuscript’s AI disclosure. The selector highlights a 3-subset and its four containing 4-subsets in the exact 70-vertex middle-levels incidence graph. This is a schematic ingredient, not a fabricated drawing of the final convex polygon. All 140 incidences and degree-four counts are checked; the repository’s successful Lean build was inspected, not independently replayed.

Erdős 859 shows the exact finite mechanism of Proposition 2.3 for the prime set {2, 3, 5, 7}. Each of the sixteen vertices is a divisibility pattern, drawn as the graded subset lattice; a vertex is lit when the target is already a sum of distinct divisors of the product of its primes, and the exact density mass of the lit vertices is a lower bound for d(t). `python3 papers/verify_erdos859.py` regenerates every displayed value in exact rational arithmetic. It computes each d(t) twice by independent methods — a prime-power model and a full-period scan — and requires them to agree for t ≤ 12; it checks all 24 certificates against Proposition 2.3, and confirms the lit sets are upward closed as Lemma 2.2 requires. Twenty-four small targets illustrate one proposition and carry no information about the t → ∞ lower limit; δ is reproduced from the manuscript, not fitted to the data. The companion Lean file's SHA-256 was matched against the digest recorded in Section 6; it was not recompiled here.

Erdős 1062 shows the two-prime grid S(n) = {2ᵃ3ᵇ ≤ n} behind the exact formula, with a largest fork-free subset lit and its maximal elements in copper; a second view shows the union S(n) ∪ 5·S(n/5) and the single forced loss for n ∈ [270, 320); a third plots the exact ratio f(n)/n for n ≤ 324 against c. `python3 papers/verify_erdos1062.py` regenerates every displayed value in exact integer and rational arithmetic. It searches every grid S(x), x ≤ 324, exhaustively and matches R(x); searches every union S(t) ∪ 5·S(t/5) exhaustively, confirming the loss of exactly one element for t ∈ [270, 320) and the forced elements of Lemma 3.1 in every maximum configuration; pins f(n) for each n ≤ 324 by an upper bound that sums the exhaustive class maxima and a fork-free set of that size rebuilt from the manuscript’s Section 4 construction, with brute force agreeing for n ≤ 40; encloses c twice, by exact integration over E and B and by the coefficient series, agreeing with the manuscript’s 66 printed digits; and recomputes f(10⁶), f(10¹²), f(10²⁴) from the formula. Finite checks say nothing about the limit or its irrationality. The companion Lean body’s size and SHA-256 prefix were matched against Section 8.4; it was not recompiled here.

The small E944 graph illustrates punctured colorings and is explicitly **not** an edge-resilient witness. Green 47 concerns exact containment, Green 51 the one-half-density regime, and Green 40 radius two. Each entry records its own remaining scope limits.

## Static hosting

Run `python3 prepare-static.py` to copy the public files into `dist/`. `.openai/hosting.json` binds the existing private Sites preview. Keep the static output matched to the root source when publishing.

Google Fonts provides Space Grotesk and IBM Plex Mono, with system fallbacks.
