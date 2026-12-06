import MumfordUpstream.CurveCupHodge
import Mumford.DualCoefficientExtension
import Mathlib.RingTheory.Flat.Basic

/-! The actual complementary cup product in complex Betti cohomology
is left-nondegenerate by rational Poincaré duality and scalar extension. -/

namespace Mumford.Betti.ComplementaryComplexCup

open CategoryTheory OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.AbelianVariety.ExteriorCohomologyComplexCup.Constructions
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM CohomologyBaseChange.CM
open Cohomology.Singular.RationalComplex Products.CupCohomology
open Mumford.DualCoefficientExtension
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

private abbrev pointSpace (X : Variety) := Betti.Scheme.schemePointSpace X.toOver

private abbrev coefficient (X : Variety) (p : ℕ) :=
  singularCohomologyComplexification (pointSpace X) p

private def coefficientCup (X : Variety) (p q : ℕ) :
    Complexification (X.rationalCohomology p) →ₗ[ℂ]
      Complexification (X.rationalCohomology q) →ₗ[ℂ] X.complexCohomology (p + q) :=
  ((singularCohomologyCup (R := ℂ) (pointSpace X) p q).comp (coefficient X p)).compl₂
    (coefficient X q)

private theorem coefficientCup_tmul (X : Variety) (p q : ℕ) (a b : ℂ)
    (x : X.rationalCohomology p) (y : X.rationalCohomology q) :
    coefficientCup X p q (a ⊗ₜ[ℚ] x) (b ⊗ₜ[ℚ] y) = (a * b) •
      rationalToComplexCohomology (pointSpace X) (p + q)
        (singularCohomologyCup (R := ℚ) (pointSpace X) p q x y) := by
  change singularCohomologyCup (R := ℂ) (pointSpace X) p q
    (coefficient X p (a ⊗ₜ[ℚ] x)) (coefficient X q (b ⊗ₜ[ℚ] y)) = _
  simp only [singularCohomologyComplexification_tmul,map_smul,LinearMap.smul_apply,smul_smul]
  rw [mul_comm b a]
  exact congrArg ((a * b) • ·) (rationalToComplex_cup (pointSpace X) p q x y).symm

private def rectangularPairing (X : Variety) (p q : ℕ) (h : p + q = 2 * X.complexDimension) :
    Complexification (X.rationalCohomology p) →ₗ[ℂ]
      Module.Dual ℂ (Complexification (X.rationalCohomology q)) :=
  dualCoefficientMap.comp ((pairingLinear X p q h).baseChange ℂ)

private theorem rectangularPairing_apply (X : Variety) (p q : ℕ)
    (h : p + q = 2 * X.complexDimension)
    (a : Complexification (X.rationalCohomology p))
    (b : Complexification (X.rationalCohomology q)) :
    rectangularPairing X p q h a b =
      evaluateComplexOnRationalHomology (pointSpace X) (p + q) (coefficientCup X p q a b)
        (rationalFundamental X (p + q) h) := by
  induction a using TensorProduct.inductionOn with
  | tmul a x =>
    induction b using TensorProduct.inductionOn with
    | tmul b y =>
      simp only [rectangularPairing, LinearMap.comp_apply, LinearMap.baseChange_tmul,
        dualCoefficientMap_tmul, coefficientCup_tmul, evaluateComplexOnRationalHomology_smul_rational,
        pairingLinear_apply, pairing_eq_evaluate_cup]
      rw [Algebra.smul_def]
      let z := (Cohomology.Singular.Evaluation.singularEvaluation (ModuleCat.of ℚ ℚ)
        (pointSpace X) (p + q)) (singularCohomologyCup (R := ℚ) (pointSpace X) p q x y)
        (rationalFundamental X (p + q) h)
      change a * (b * algebraMap ℚ ℂ z) = algebraMap ℚ ℂ z * (a * b)
      ring
    | add y z hy hz => simp only [map_add,LinearMap.add_apply,hy,hz]
  | add x z hx hz => simp only [map_add,LinearMap.add_apply,hx,hz]

/-- An actual complex class is zero if its cup product with every complex
class in the complementary degree vanishes. -/
theorem eq_zero_of_forall_complementaryComplexCup_eq_zero (X : Variety) (p q : ℕ)
    (h : p + q = 2 * X.complexDimension) (a : X.complexCohomology p)
    (ha : ∀ b : X.complexCohomology q,
      singularCohomologyCup (R := ℂ) (pointSpace X) p q a b = 0) : a = 0 := by
  let e := bettiComplexificationEquiv X p
  let x := e.symm a
  have he : coefficient X p x = a := by
    exact (LinearMap.congr_fun (bettiComplexificationEquiv_toLinearMap X p).symm x).trans
      (e.apply_symm_apply a)
  have hd : Function.Injective (pairingLinear X p q h) := by
    intro u v huv
    apply eq_of_pairing_eq X p q h
    intro b
    exact LinearMap.congr_fun huv b
  let _ : Module.Free ℚ ℂ := Module.Free.of_divisionRing ℚ ℂ
  let _ : Module.Flat ℚ ℂ := Module.Flat.of_free
  have hrect : Function.Injective (rectangularPairing X p q h) :=
    dualCoefficientMap_injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap (pairingLinear X p q h) hd)
  have hx : x = 0 := by
    apply hrect
    apply LinearMap.ext
    intro y
    rw [rectangularPairing_apply]
    change evaluateComplexOnRationalHomology (pointSpace X) (p + q)
      (singularCohomologyCup (R := ℂ) (pointSpace X) p q (coefficient X p x) (coefficient X q y))
      (rationalFundamental X (p + q) h) = (rectangularPairing X p q h 0) y
    rw [he, ha, map_zero, LinearMap.zero_apply]
    exact (congrArg (fun f : Module.Dual ℂ (Complexification (X.rationalCohomology q)) => f y)
      (rectangularPairing X p q h).map_zero).symm
  exact (e.apply_symm_apply a).symm.trans ((congrArg e hx).trans e.map_zero)

#print axioms eq_zero_of_forall_complementaryComplexCup_eq_zero

end
end Mumford.Betti.ComplementaryComplexCup
