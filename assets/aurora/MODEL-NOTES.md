# AURORA paddle-arm visualization

Derived from the recovered `Test.xacro` and its twelve original STL meshes.
The end effector is the actual round paddle mesh (`component11_1.stl`). This
is the paddle adaptation, not the claw assembly shown in the final report.

Mesh dimensions are converted from millimeters to meters. URDF visual origins,
joint origins and axes are preserved. The binary contains exact indexed triangle
surfaces plus deterministic samples from those surfaces. No substitute arm or
end-effector geometry is used. The GLB preserves a named articulated hierarchy.
Source SHA-256 values and mesh bounds are recorded in `paddle-arm.json`.

The ten-second sweep is newly authored for inspecting articulation. It is not a
recorded hardware demonstration, trained-policy output, or collision-checked
trajectory. Its small amplitudes are presentation choices, not hardware limits.
Neutral point colors are also presentation choices; STL files contain no color.

The original URDF and STL archive is retained with the project source documents.
The public JSON records the source hashes, dimensions, joint transforms, and
geometry counts; the GLB provides the portable articulated export.
