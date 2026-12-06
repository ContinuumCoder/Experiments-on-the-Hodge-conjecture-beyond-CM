import MumfordUpstream.PrimitiveFibreGysin

/-! The primitive middle pairing test depends only on the positive ray of a Kähler class. -/

namespace Mumford.Betti

open CategoryTheory OAI.AlgebraicGeometry
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.ProjectivePairing.CM.Abelian

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

def PrimitiveMiddleHodgeRiemannFour (X : Variety) (hX : X.complexDimension = 4)
    (c : X.rationalCohomology 2) : Prop :=
  ∀ (i : Bidegree 4) (z : X.complexCohomology 4),
    z ∈ hodgePiece X.presentation 4 i →
    singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace) 4 2 z (X.rationalCohomologyInclusion 2 c) = 0 →
    projectiveComplexPairing X 4 4 (by omega) z (bettiConjugation X.presentation 4 z) = 0 →
    z = 0

private theorem primitiveCup_nsmul_eq_zero_iff {X : Variety} (z : X.complexCohomology 4)
    (c : X.rationalCohomology 2) (d : ℕ) (hd : d ≠ 0) :
    singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace) 4 2 z
      (X.rationalCohomologyInclusion 2 (d • c)) = 0 ↔
      singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace) 4 2 z
        (X.rationalCohomologyInclusion 2 c) = 0 := by
  let L := singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace) 4 2 z
  change L ((X.rationalCohomologyInclusion 2).hom (d • c)) = 0 ↔
    L ((X.rationalCohomologyInclusion 2).hom c) = 0
  rw [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_zero]
  exact or_iff_right (Nat.cast_ne_zero.mpr hd)

/-- Replacing a nonzero multiple of the Kähler class by its primitive ray
preserves the degree-four pairing criterion. -/
theorem primitiveMiddleHodgeRiemannFour_nsmul {X : Variety} (hX : X.complexDimension = 4)
    (c : X.rationalCohomology 2) (d : ℕ) (hd : d ≠ 0) :
    PrimitiveMiddleHodgeRiemannFour X hX (d • c) ↔ PrimitiveMiddleHodgeRiemannFour X hX c := by
  constructor
  · intro h i z htype hcup hpair
    exact h i z htype ((primitiveCup_nsmul_eq_zero_iff z c d hd).mpr hcup) hpair
  · intro h i z htype hcup hpair
    exact h i z htype ((primitiveCup_nsmul_eq_zero_iff z c d hd).mp hcup) hpair

#print axioms primitiveMiddleHodgeRiemannFour_nsmul

end
end Mumford.Betti
