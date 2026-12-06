import MumfordUpstream.RelativeRationalComplex
import MumfordUpstream.RationalBettiComplexification
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Complexification by the actual rational-to-complex map of relative
singular cochain complexes. -/

namespace MumfordUpstream

open CategoryTheory
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.PositiveCohomologyConjugation.CM.Construction
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C := ModuleCat.of ℂ ℂ

/-- Extend the map on relative classes induced by the inclusion of
rational into complex cochains, retaining its ordinary pullback. -/
def relativeCochainCoefficientExtension (X : TopCat.{0}) (V : Set X) (n : ℕ) :
    ℂ ⊗[ℚ] relativeSingularCohomology Q X V n →ₗ[ℂ] relativeSingularCohomology C X V n :=
  (rationalToComplexRelativeCohomology X V n).hom.liftBaseChange ℂ

theorem relativeCochainCoefficientExtension_tmul (X : TopCat.{0}) (V : Set X) (n : ℕ)
    (a : ℂ) (z : relativeSingularCohomology Q X V n) :
    relativeCochainCoefficientExtension X V n (a ⊗ₜ[ℚ] z) =
      a • rationalToComplexRelativeCohomology X V n z :=
  LinearMap.liftBaseChange_tmul ℂ (rationalToComplexRelativeCohomology X V n).hom a z

theorem relativeCochainCoefficientExtension_pullback {X Y : TopCat.{0}} (f : X ⟶ Y)
    {U : Set X} {V : Set Y} (h : Set.MapsTo f U V) (n : ℕ)
    (z : ℂ ⊗[ℚ] relativeSingularCohomology Q Y V n) :
    relativeSingularCohomologyMap C f h n (relativeCochainCoefficientExtension Y V n z) =
      relativeCochainCoefficientExtension X U n ((relativeSingularCohomologyMap Q f h n).hom.baseChange ℂ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a z =>
    rw [LinearMap.baseChange_tmul,relativeCochainCoefficientExtension_tmul,
      relativeCochainCoefficientExtension_tmul,map_smul]
    exact congrArg (a • ·) (rationalToComplexRelativeCohomology_pullback f h n z).symm

theorem relativeCochainCoefficientExtension_connecting (X : TopCat.{0}) (V : Set X) (n : ℕ)
    (z : ℂ ⊗[ℚ] Basic.singularCohomology Q (TopCat.of V) n) :
    relativeCochainCoefficientExtension X V (n+1) ((relativeCohomologyConnecting Q X V n).hom.baseChange ℂ z) =
      relativeCohomologyConnecting C X V n (singularCohomologyComplexification (TopCat.of V) n z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a z =>
    rw [LinearMap.baseChange_tmul,relativeCochainCoefficientExtension_tmul,
      singularCohomologyComplexification_tmul,map_smul]
    exact congrArg (a • ·) (rationalToComplexRelativeCohomology_connecting X V n z)

#print axioms relativeCochainCoefficientExtension_pullback
#print axioms relativeCochainCoefficientExtension_connecting

end
end MumfordUpstream
