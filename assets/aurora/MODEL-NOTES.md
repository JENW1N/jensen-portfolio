# AURORA CAD visualization assets

## Paired surface viewer

The current `aurora-cad.js` surface viewer renders two independently posed arms.
Both retain the five moving axes of the recovered URDF. `pair-manifest.json`
and `pair-meshes.bin` contain the original twelve paddle-arm meshes and three
authentic claw bodies from the recovered Fusion print exports: **Claw v6**
(fixed jaw and servo cage) and **Claw Gripper v7** (moving jaw). Each source
file's SHA-256 is recorded alongside its mesh. Smoothing splits face indexing
at creases; every source triangle is preserved. Float32 conversion changes
coordinates by at most 0.000000030 meters.

The claw bodies' display mounting pose is reconstructed at the original URDF
wrist flange. It is an illustrative assembly placement, not a recovered Fusion
mate or a measurement of the demonstration rig. Claw articulation is not
animated: the five original arm joints carry the tool as a rigid assembly.
The original claw geometry is never replaced by a generic claw primitive.

The paired viewer uses an authored eighteen-second loop with slow, small joint
motion. It is not a recorded hardware demonstration, trained-policy output, or
collision-checked trajectory. The motion amplitudes are presentation choices,
not hardware limits. Matte ivory, graphite and copper surface colors, crease
lines, and contact shadows are also presentation choices. Its WebGL renderer
uses no network dependencies.

## Legacy single-paddle asset

The downloadable `aurora-paddle-arm.glb`, `paddle-arm.json`, and `paddle-arm.bin`
describe the earlier single-paddle asset, separate from the current paired
surface viewer.

Derived from the recovered `Test.xacro` and its twelve original STL meshes.
The end effector is the actual round paddle mesh (`component11_1.stl`). This
is the paddle adaptation, not the claw assembly shown in the final report.

Mesh dimensions are converted from millimeters to meters. URDF visual origins,
joint origins and axes are preserved. The binary contains exact indexed triangle
surfaces plus deterministic samples from those surfaces. No substitute arm or
end-effector geometry is used. The GLB preserves a named articulated hierarchy.
Source SHA-256 values and mesh bounds are recorded in `paddle-arm.json`.

This legacy asset's ten-second sweep was authored for inspecting articulation.
It is not a recorded hardware demonstration, trained-policy output, or
collision-checked trajectory. Its small amplitudes are presentation choices,
not hardware limits. The neutral point colors in its earlier point-rendered
preview are presentation choices; STL files contain no color.

The original URDF and STL archive is retained with the project source documents.
The public JSON records the source hashes, dimensions, joint transforms, and
geometry counts; the GLB provides the portable articulated export.
