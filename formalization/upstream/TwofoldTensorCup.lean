import MumfordUpstream.ActualDivisorCupsOverField

/-! # The twofold tensor comparison is the actual Betti cup -/

namespace Mumford.ExteriorTensor

open Module OAI.AlgebraicGeometry
open Mumford.ExteriorSquare Mumford.MixedKunnethCoefficientCup Mumford.ActualDivisorSquare
open scoped TensorProduct

noncomputable section

/-- At degree two the split exterior comparison sends an ordered pure tensor
to the actual cup of the two classes over the coefficient field. -/
theorem toCohomology_two_tprod {A : AbelianVariety} {J : HodgeOne A}
    {K ι : Type*} [Field K] [Algebra ℚ K] [LinearOrder ι]
    (C : CupComparison A J) (b : Basis ι ℚ (A.variety.rationalCohomology 1)) (x y : extendedH1 K A) :
    toCohomology C 2 b (PiTensorProduct.tprod K (![x, y] : Fin 2 → extendedH1 K A)) =
      coefficientBettiCup K (Betti.Scheme.schemePointSpace A.toOver) 1 1 x y := by
  rw [coefficientBettiCup_eq_wedge C b, toCohomology, LinearMap.comp_apply, wedge_tprod] <;> rfl

#print axioms toCohomology_two_tprod

end

end Mumford.ExteriorTensor
