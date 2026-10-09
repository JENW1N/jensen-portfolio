/-
Copyright (c) 2026 Jensen Kohlmeyer, Grant Huffman, Will Howe and Liam Kruer.
Released under the Apache 2.0 license.
-/
import CirclePacking.EighteenOptimality
import CirclePacking.EighteenLocalExclusion
/-!
# Eighteen equal circles in a circle

The exact hexagonal construction and the matching global exclusion establish
the least container radius.
-/
noncomputable section
namespace EighteenCirclesInACircle
open scoped NNReal

def candidateRadius : ℝ≥0 := CirclePacking.hexContainerRadius

theorem candidate_packing : Nonempty
    (SquarePacking.Packing 18 SquarePacking.UnitCircle (SquarePacking.Circle candidateRadius)) :=
  CirclePacking.eighteen_hexagonal_packing

theorem isLeast : IsLeast {r : ℝ≥0 | Nonempty (SquarePacking.Packing 18
    SquarePacking.UnitCircle (SquarePacking.Circle r))} candidateRadius := by
  exact isLeast_of_local_exclusion
    (fun w p B hradial hb hB hl => LocalExclusion.localBoxCheck_sound p B w hradial hb hB hl)

end EighteenCirclesInACircle
#print axioms EighteenCirclesInACircle.candidate_packing
#print axioms EighteenCirclesInACircle.isLeast
