import OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.PolarizationFromPositiveForm
import Mathlib.RingTheory.Flat.Basic

/-! # Pullback of a weight-one polarization along an injective Hodge map -/

namespace Mumford.Betti

open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM
open HodgeComparison.PolarizationFromPositiveForm.CM.Construction
open scoped TensorProduct

noncomputable section

variable {U V : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]

private theorem pairing_baseChange_pullback (B : LinearMap.BilinForm ℚ V) (f : U →ₗ[ℚ] V)
    (x y : Complexification U) :
    LinearMap.BilinForm.baseChange ℂ (B.compl₁₂ f f) x y =
      B.baseChange ℂ (f.baseChange ℂ x) (f.baseChange ℂ y) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul s a =>
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul t b =>
      simp only [LinearMap.BilinForm.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.compl₁₂_apply]

private theorem coefficientConjugation_natural (f : U →ₗ[ℚ] V) (x : Complexification U) :
    f.baseChange ℂ (coefficientConjugation U x) = coefficientConjugation V (f.baseChange ℂ x) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul s a => rfl

/-- Hodge restrictions inherit the polarization, with a specified rational
bilinear form and with positivity checked on actual complexification. -/
def weightOnePolarizationPullback (H : WeightOneHodgeStructure U) (J : WeightOneHodgeStructure V)
    (P : CM.Polarization.WeightOnePolarization J) (f : U →ₗ[ℚ] V)
    (hf : Function.Injective f) (hT : IsHodgeMap H J f) : CM.Polarization.WeightOnePolarization H :=
  weightOnePolarizationOfPositive H (P.form.compl₁₂ f f)
    (fun x => P.alternating (f x))
    (by
      intro x hx y hy
      rw [pairing_baseChange_pullback]
      exact P.holomorphic_isotropic _ (hT x hx) _ (hT y hy))
    (by
      intro x hx hn
      have hinj : Function.Injective (f.baseChange ℂ) :=
        TensorProduct.map_injective_of_flat_flat (LinearMap.id : ℂ →ₗ[ℚ] ℂ) f Function.injective_id hf
      have hne : f.baseChange ℂ x ≠ 0 := fun he => hn (hinj (he.trans (map_zero _).symm))
      rw [pairing_baseChange_pullback, coefficientConjugation_natural]
      exact P.hodge_positive _ (hT x hx) hne)

@[simp] theorem weightOnePolarizationPullback_form (H : WeightOneHodgeStructure U) (J : WeightOneHodgeStructure V)
    (P : CM.Polarization.WeightOnePolarization J) (f : U →ₗ[ℚ] V)
    (hf : Function.Injective f) (hT : IsHodgeMap H J f) :
    (weightOnePolarizationPullback H J P f hf hT).form = P.form.compl₁₂ f f := rfl

#print axioms weightOnePolarizationPullback

end

end Mumford.Betti
