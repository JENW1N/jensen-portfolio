import CirclePacking.SeventeenOptimality
import CirclePacking.SeventeenPolarProfile
/-! Exact seventeen-circle packing and its least container radius. -/
noncomputable section
open scoped NNReal
namespace SeventeenCirclesInACircle

def candidateCenterRadius : ℝ := Classical.choose RadicalCertificate.root_exists
lemma candidateCenterRadius_mem : candidateCenterRadius ∈ constructionBracket :=
  (Classical.choose_spec RadicalCertificate.root_exists).1
lemma candidateCenterRadius_root : closureResidual candidateCenterRadius = 0 :=
  (Classical.choose_spec RadicalCertificate.root_exists).2

def candidateRadius : ℝ≥0 := radiusFor candidateCenterRadius candidateCenterRadius_mem

theorem candidate_packing : Nonempty (SquarePacking.Packing 17 SquarePacking.UnitCircle (SquarePacking.Circle candidateRadius)) :=
  packing_for_root candidateCenterRadius_mem candidateCenterRadius_root

theorem isLeast : IsLeast {r : ℝ≥0 | Nonempty (SquarePacking.Packing 17
    SquarePacking.UnitCircle (SquarePacking.Circle r))} candidateRadius := by
  exact isLeast_of_local_exclusion candidateCenterRadius_mem candidateCenterRadius_root
    (fun w p B _ hb hB hl => PolarProfile.localBoxCheck_sound
      candidateCenterRadius_mem candidateCenterRadius_root p hb hB hl)

end SeventeenCirclesInACircle
#print axioms SeventeenCirclesInACircle.candidate_packing
#print axioms SeventeenCirclesInACircle.isLeast
