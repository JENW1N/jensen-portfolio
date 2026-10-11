# AURORA CAD visualization assets

## Paired surface viewer

The current `aurora-cad.js` surface viewer pairs the original paddle-arm export
with the recovered laundry claw. `pair-manifest.json` and `pair-meshes.bin`
contain the original URDF meshes and the authentic **Claw v6**, **Claw Gripper
v7**, and **Arm Claw Connector v6** print geometry. The two claw-end servo
instances use the original matching servo STEP geometry. Source filenames,
SHA-256 values, transforms, and geometry counts are recorded in the manifest.
Smoothing splits face indexing at creases without changing the part shapes.
The pair contains 18 unique meshes and 365,474 source triangles. The servo
geometry is stored once and instanced at the two recovered tool positions.

The claw's relative assembly arrangement comes from saved Fusion component
placements, including the final gripper transform override, connector, and
both servos. It was checked against the original saved assembly preview.
The STEP matches the native raw housing geometry after the
centimeter-to-millimeter conversion. Its displayed placement uses the saved
internal housing-part transform, rather than the outer servo occurrence
alone. Native fastener placements independently confirm that the complete
STEP follows this same transform. The recovered claw servo shaft and jaw
pivot align within 0.03 mm; no part is positioned by eye.

The recovered tool is attached through a shared distal-arm coordinate frame.
A rigid correspondence between the original URDF link and the saved Testing
assembly matches 7,928 mesh vertices within 0.001 mm. The saved Final Assembly
and Testing Arm Section 2 placements then transfer the original tool mounting
arrangement into the URDF frame. This replaces the earlier guessed mounting
rotation. The two arm exports contain small tessellation/revision differences;
the whole displayed arm is not claimed to be a new native Fusion export.

The display pose, motion, camera, matte ivory/graphite/copper colors, crease
lines, and contact shadows are presentation choices. Any movement shown is
authored illustration, not a recorded demonstration, trained-policy output,
collision-checked trajectory, or statement of hardware limits. The claw jaw
and left arm are held fixed; the paddle arm retains its illustrative joint
motion. Both can be inspected by rotating the view. The WebGL renderer uses
no network dependencies.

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
