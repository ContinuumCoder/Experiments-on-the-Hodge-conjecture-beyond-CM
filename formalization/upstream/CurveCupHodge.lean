import MumfordUpstream.BettiProjectionFormula
import OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs
import OAI.AlgebraicGeometry.AbelianVariety.ExteriorCohomologyComplexCup
import OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.CupPurity

/-! # The actual curve cup pairing in weight one -/

namespace Mumford.Betti

open CategoryTheory OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM CohomologyBaseChange.CM
open OAI.AlgebraicGeometry.AbelianVariety.ExteriorCohomologyComplexCup.Constructions
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.CupPurity.CM.Abelian
open Cohomology.Singular.RationalComplex Products.CupCohomology
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev analytic (X : Variety) := Betti.Scheme.schemePointSpace X.toOver

private abbrev coefficients (X : Variety) (p : ℕ) := singularCohomologyComplexification (analytic X) p

private def complexMiddleCup (X : Variety) (p : ℕ) :
    Complexification (X.rationalCohomology p) →ₗ[ℂ] Complexification (X.rationalCohomology p) →ₗ[ℂ]
      X.complexCohomology (p + p) :=
  ((singularCohomologyCup (R := ℂ) (analytic X) p p).comp (coefficients X p)).compl₂ (coefficients X p)

private theorem complexMiddleCup_tmul (X : Variety) (p : ℕ) (a b : ℂ)
    (x y : X.rationalCohomology p) :
    complexMiddleCup X p (a ⊗ₜ[ℚ] x) (b ⊗ₜ[ℚ] y) =
      (a * b) • rationalToComplexCohomology (analytic X) (p + p)
        (singularCohomologyCup (R := ℚ) (analytic X) p p x y) := by
  change singularCohomologyCup (R := ℂ) (analytic X) p p
    (coefficients X p (a ⊗ₜ[ℚ] x)) (coefficients X p (b ⊗ₜ[ℚ] y)) = _
  simp only [singularCohomologyComplexification_tmul,map_smul,LinearMap.smul_apply,smul_smul]
  rw [mul_comm b a]
  exact congrArg ((a * b) • ·) (rationalToComplex_cup (analytic X) p p x y).symm

private theorem pairingLinear_baseChange_eq_trace (X : Variety) (p : ℕ)
    (h : p + p = 2 * X.complexDimension) (x y : Complexification (X.rationalCohomology p)) :
    LinearMap.BilinForm.baseChange ℂ (pairingLinear X p p h) x y =
      evaluateComplexOnRationalHomology (analytic X) (p + p) (complexMiddleCup X p x y)
        (rationalFundamental X (p + p) h) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | tmul b y =>
      rw [LinearMap.BilinForm.baseChange_tmul,complexMiddleCup_tmul,
        evaluateComplexOnRationalHomology_smul_rational,pairingLinear_apply,pairing_eq_evaluate_cup]
      rfl
    | add y z hy hz => simp only [map_add,LinearMap.add_apply,hy,hz]
  | add x z hx hz => simp only [map_add,LinearMap.add_apply,hx,hz]

/-- In complementary middle degrees, vanishing of the native cup product
implies vanishing of the canonical complexified Poincaré pairing. -/
theorem pairingLinear_baseChange_eq_zero_of_middleCup_eq_zero (X : Variety) (p : ℕ)
    (h : p + p = 2 * X.complexDimension) (x y : Complexification (X.rationalCohomology p))
    (hCup : singularCohomologyCup (R := ℂ) (analytic X) p p
      (coefficients X p x) (coefficients X p y) = 0) :
    LinearMap.BilinForm.baseChange ℂ (pairingLinear X p p h) x y = 0 := by
  rw [pairingLinear_baseChange_eq_trace]
  change evaluateComplexOnRationalHomology (analytic X) (p + p)
    (singularCohomologyCup (R := ℂ) (analytic X) p p
      (coefficients X p x) (coefficients X p y)) (rationalFundamental X (p + p) h) = 0
  rw [hCup, map_zero, LinearMap.zero_apply]

/-- The curve pairing is alternating and nondegenerate on rational H¹. -/
theorem curvePairing_alternating_nondegenerate (C : Variety) (hC : C.complexDimension = 1) :
    let Q : LinearMap.BilinForm ℚ (C.rationalCohomology 1) := pairingLinear C 1 1 (by simp [hC])
    Q.IsAlt ∧ Q.Nondegenerate := by
  let h : 1 + 1 = 2 * C.complexDimension := by simp [hC]
  have hskew (a b : C.rationalCohomology 1) : pairing C 1 1 h a b = -pairing C 1 1 h b a := by
    simpa using pairing_middle_graded_comm C 1 h a b
  refine ⟨fun x => ?_, ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · change pairing C 1 1 h x x = 0
    linarith [hskew x x]
  · apply eq_of_pairing_eq C 1 1 h
    intro y
    change (pairingLinear C 1 1 h) x y = (pairingLinear C 1 1 h) 0 y
    rw [hx y,map_zero,LinearMap.zero_apply]
  · apply eq_of_pairing_eq C 1 1 h
    intro y
    change pairing C 1 1 h x y = (pairingLinear C 1 1 h) 0 y
    rw [hskew,← pairingLinear_apply,hx y,neg_zero,map_zero,LinearMap.zero_apply]

/-- In holomorphic degree one the curve’s actual cup pairing vanishes
by the geometric bidegree of the top cup. -/
theorem curvePairing_holomorphic_isotropic (C : Variety) (hC : C.complexDimension = 1)
    (H : WeightOneHodgeStructure (C.rationalCohomology 1)) (hH : IsCanonicalH1 C H)
    (x : Complexification (C.rationalCohomology 1)) (hx : x ∈ H.holomorphic)
    (y : Complexification (C.rationalCohomology 1)) (hy : y ∈ H.holomorphic) :
    LinearMap.BilinForm.baseChange ℂ (pairingLinear C 1 1 (by simp [hC])) x y = 0 := by
  rw [hH.1] at hx hy
  have he : complexMiddleCup C 1 x y = 0 :=
    pure_top_cup_eq_zero C 1 0 1 0 (by simp [hC]) (by decide)
      (coefficients C 1 x) (coefficients C 1 y) hx hy
  rw [pairingLinear_baseChange_eq_trace,he,map_zero,LinearMap.zero_apply]

#print axioms curvePairing_alternating_nondegenerate
#print axioms curvePairing_holomorphic_isotropic

end

end Mumford.Betti
