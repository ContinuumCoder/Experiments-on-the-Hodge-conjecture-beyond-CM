import MumfordUpstream.PrimitiveFibreGysin

/-! The primitive middle pairing test depends only on the positive ray of a Kähler class. -/

namespace Mumford.Betti

open CategoryTheory OAI.AlgebraicGeometry
open OAI.AlgebraicTopology.Products.CupCohomology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private theorem primitiveCup_nsmul_eq_zero_iff {X : Variety} (z : X.complexCohomology 5)
    (c : X.rationalCohomology 2) (d : ℕ) (hd : d ≠ 0) :
    singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace) 5 2 z
      (X.rationalCohomologyInclusion 2 (d • c)) = 0 ↔
      singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace) 5 2 z
        (X.rationalCohomologyInclusion 2 c) = 0 := by
  let L := singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace) 5 2 z
  change L ((X.rationalCohomologyInclusion 2).hom (d • c)) = 0 ↔
    L ((X.rationalCohomologyInclusion 2).hom c) = 0
  rw [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_zero]
  exact or_iff_right (Nat.cast_ne_zero.mpr hd)

/-- Replacing a nonzero multiple of the Kähler class by its primitive ray
preserves the degree-five pairing criterion. -/
theorem primitiveMiddleHodgeRiemannFive_nsmul {X : Variety} (hX : X.complexDimension = 5)
    (c : X.rationalCohomology 2) (d : ℕ) (hd : d ≠ 0) :
    PrimitiveMiddleHodgeRiemannFive X hX (d • c) ↔ PrimitiveMiddleHodgeRiemannFive X hX c := by
  constructor
  · intro h i z htype hcup hpair
    exact h i z htype ((primitiveCup_nsmul_eq_zero_iff z c d hd).mpr hcup) hpair
  · intro h i z htype hcup hpair
    exact h i z htype ((primitiveCup_nsmul_eq_zero_iff z c d hd).mp hcup) hpair

#print axioms primitiveMiddleHodgeRiemannFive_nsmul

end
end Mumford.Betti
