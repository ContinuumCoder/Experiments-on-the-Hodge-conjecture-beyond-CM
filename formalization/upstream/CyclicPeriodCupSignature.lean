import MumfordUpstream.CyclicPeriodDimension
import MumfordUpstream.CyclicPeriodPrimitiveBettiRank
import OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerTopTrace

/-! The signs of the compact cup pairing on the actual Hodge pieces
of the period curves. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.WeightOne.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.TopCup.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerTopTrace.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.BettiConjugation.CM.Construction
open OAI.AlgebraicTopology.Products.CupGradedCommutativity

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev V := compactPeriodVariety b p hp
private abbrev B := compactPeriodBettiH1 b p hp
private abbrev J := conjugateBettiH1 (V b p hp)

/-- The value of (i) times the native compact cup trace with coefficient
conjugation in the second argument. -/
def compactPeriodCupForm (x y : B b p hp) : ℂ :=
  Complex.I * fubiniStudyTopTrace (V b p hp) 0
    (complexH1TopCup (V b p hp) 0 x (J b p hp y))

private theorem compactPeriod_model_finrank : Module.finrank ℂ (V b p hp).analyticModel = 1 := by
  rw [(V b p hp).analyticModel_complex_finrank, compactPeriod_complexDimension]

private theorem conjugation_involutive (v : B b p hp) :
    J b p hp (J b p hp v) = v := by
  let X := V b p hp
  let e := bettiComplexificationEquiv X 1
  have h (u : Complexification (X.rationalCohomology 1)) :
      J b p hp (e u) = e (coefficientConjugation _ u) :=
    (complexification_conjugation X u).symm
  obtain ⟨u, rfl⟩ := e.surjective v
  rw [h, h, coefficientConjugation_involutive]

private theorem topCup_swap (x y : B b p hp) :
    complexH1TopCup (V b p hp) 0 y x = -complexH1TopCup (V b p hp) 0 x y := by
  let X := V b p hp
  let T := Betti.Scheme.schemePointSpace X.toOver
  let F := (OAI.AlgebraicTopology.Products.CupCohomology.singularCohomologyCup (R := ℂ) T 2 (0 + 0)).flip
    (X.rationalCohomologyInclusion (0 + 0)
      (ComplexMultiplication.HodgeComparison.Powers.CM.Construction.fubiniStudyPowerQ X 0))
  let cup := OAI.AlgebraicTopology.Products.CupCohomology.singularCohomologyCup (R := ℂ) T 1 1
  have h : cup y x = -cup x y := by
    have hv := singularCohomologyCup_graded_comm T y x
    simpa [OAI.AlgebraicTopology.Products.CupCohomologyAlgebra.cohomologyCast] using hv
  change F (cup y x) = -F (cup x y)
  rw [h, map_neg]

theorem compactPeriodCupForm_positive (x : B b p hp)
    (hx : x ∈ (V b p hp).pureBettiSubspace 1 0) (hn : x ≠ 0) :
    0 < (compactPeriodCupForm b p hp x x).re :=
  fubiniStudyTopTrace_holomorphic_positive (V b p hp) 0
    (compactPeriod_model_finrank b p hp).symm x hx hn

theorem compactPeriodCupForm_negative (x : B b p hp)
    (hx : x ∈ (V b p hp).pureBettiSubspace 0 1) (hn : x ≠ 0) :
    (compactPeriodCupForm b p hp x x).re < 0 := by
  let u := J b p hp x
  have hu : u ∈ (V b p hp).pureBettiSubspace 1 0 :=
    conjugateBettiH1_antiholomorphic _ _ hx
  have hn₀ : u ≠ 0 := by
    intro hz
    apply hn
    have h := conjugation_involutive b p hp x
    rwa [show J b p hp x = 0 from hz, map_zero, eq_comm] at h
  have he : compactPeriodCupForm b p hp u u = -compactPeriodCupForm b p hp x x := by
    unfold compactPeriodCupForm
    rw [show J b p hp u = x from conjugation_involutive b p hp x, topCup_swap b p hp x u,
      map_neg, mul_neg]
  have h := compactPeriodCupForm_positive b p hp u hu hn₀
  rwa [he, Complex.neg_re, neg_pos] at h

theorem compactPeriodCupForm_mixed_zero (x y : B b p hp)
    (hx : x ∈ (V b p hp).pureBettiSubspace 1 0)
    (hy : y ∈ (V b p hp).pureBettiSubspace 0 1) :
    compactPeriodCupForm b p hp x y = 0 := by
  unfold compactPeriodCupForm
  rw [complexH1TopCup_holomorphic_zero (V b p hp) 0
    (compactPeriod_model_finrank b p hp).symm _ _ hx
    (conjugateBettiH1_antiholomorphic _ _ hy), map_zero, mul_zero]

theorem compactPeriodCupForm_diag_smul (a : ℂ) (x : B b p hp) :
    compactPeriodCupForm b p hp (a • x) (a • x) =
      (a * star a) * compactPeriodCupForm b p hp x x := by
  simp only [compactPeriodCupForm, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
  rw [show (starRingEnd ℂ) a = star a from rfl]
  ring

theorem compactPeriodCupForm_positive_smul (a : ℂ) (ha : a ≠ 0) (x : B b p hp)
    (hx : 0 < (compactPeriodCupForm b p hp x x).re) :
    0 < (compactPeriodCupForm b p hp (a • x) (a • x)).re := by
  rw [compactPeriodCupForm_diag_smul, show a * star a = (‖a‖ : ℂ) ^ 2 from Complex.mul_conj' a]
  simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos (pow_pos (norm_pos_iff.mpr ha) _) hx

#print axioms compactPeriodCupForm_positive
#print axioms compactPeriodCupForm_negative
#print axioms compactPeriodCupForm_mixed_zero

end

end MumfordUpstream.CyclicPeriodCompactCurve
