import MumfordUpstream.CubicHomogeneousNumerator
import MumfordUpstream.CubicAmbientPoleSign

/-! # Odd actual double-pole sections have the required numerator -/

namespace MumfordUpstream.CubicAmbientTopology

open Mumford.Cubic Mumford.Cubic.HolomorphicPoleCharts MumfordUpstream.CubicProjectiveTopology
open Set

noncomputable section

private theorem finiteNumerator_sign_on_first_chart (S : Set CompactAmbient)
    (hS : ∀ x ∈ S, ambientSignHomeomorphism x ∈ S) (form : GloballyRepresentedPoleForms 5 2 S)
    (hOdd : globalPoleSign 5 2 S hS form = -form) (h : ℂ) (w : Fibre) (hw : w 0 ≠ 0) :
    gluedHomogeneousNumerator false S form (h, coverSign w) = gluedHomogeneousNumerator false S form (h, w) := by
  let a : AmbientChartIndex := (false, 0)
  let x := homogeneousChartLift 0 (h, w)
  let e := normalizedPatchFrame 0
  have he := globalChartNumeratorValue_signed a 5 2 S hS form e x
  rw [hOdd, globalChartNumeratorValue_neg a 5 2 S form e x,
    globalChartNumeratorValue_top_of_basis a 2 S form e
      (fun i => fderiv ℂ (modelSign a) x (e i)) (modelSign a x),
    show e.det (fun i => fderiv ℂ (modelSign a) x (e i)) = -1 from determinant_fderiv_modelSign_zero false x] at he
  have hc : (fibreSignCoefficient a.2 ^ 3)⁻¹ ^ 2 = 1 := by norm_num [a, fibreSignCoefficient]
  rw [hc, one_mul, mul_neg_one] at he
  have hcoef := neg_injective he.symm
  have hzero : coverSign w 0 = w 0 := by simp [coverSign]
  have hw' : (h, coverSign w).2 0 ≠ 0 := fun h => hw (hzero.symm.trans h)
  rw [gluedHomogeneousNumerator_eq_chart false S form (h, coverSign w) 0 hw',
    gluedHomogeneousNumerator_eq_chart false S form (h, w) 0 hw]
  unfold numeratorOnHomogeneousChart
  change ((-1 : ℂ) ^ (0 : ℕ) * coverSign w 0) *
      globalChartNumeratorValue a 5 2 S form e (homogeneousChartLift 0 (h, coverSign w)) =
    ((-1 : ℂ) ^ (0 : ℕ) * w 0) * globalChartNumeratorValue a 5 2 S form e x
  rw [hzero, ← homogeneousChartLift_sign_zero, hcoef]

/-- The covering involution on the actual global section gives the even
covering-coordinate parity of its homogeneous numerator. -/
theorem actualDoublePoleNumerator_finite_sign_invariant (S : Set CompactAmbient)
    (hS : ∀ x ∈ S, ambientSignHomeomorphism x ∈ S) (form : GloballyRepresentedPoleForms 5 2 S)
    (hOdd : globalPoleSign 5 2 S hS form = -form) (h : ℂ) (w : Fibre) :
    (actualDoublePoleNumeratorCharts S form).finite (h, coverSign w) =
      (actualDoublePoleNumeratorCharts S form).finite (h, w) := by
  obtain ⟨p, _, he⟩ := (actualDoublePoleNumeratorCharts S form).exists_polynomial_coefficients
  let test : Fibre := ![1, 0, 0, 0, 1]
  have hTest : (actualDoublePoleNumeratorCharts S form).finite (h, coverSign test) =
      (actualDoublePoleNumeratorCharts S form).finite (h, test) :=
    finiteNumerator_sign_on_first_chart S hS form hOdd h test one_ne_zero
  rw [he, he] at hTest
  have hCover : (p 4).eval h = 0 := by
    simp [test, coverSign, Fin.sum_univ_succ] at hTest
    linear_combination (-1 / 2 : ℂ) * hTest
  rw [he, he]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = 4
  · subst i
    rw [hCover, mul_zero, mul_zero]
  · simp [coverSign, hi]

/-- Every negative degree-five double-pole section has the four polynomial
coefficients and degree bounds of the original compact-witness calculation. -/
theorem actualOddDoublePoleNumerator_exists (S : Set CompactAmbient)
    (hS : ∀ x ∈ S, ambientSignHomeomorphism x ∈ S) (form : GloballyRepresentedPoleForms 5 2 S)
    (hOdd : globalPoleSign 5 2 S hS form = -form) :
    ∃ N : OddNumerator ℂ, ∀ (h : ℂ) (w : Fibre),
      (actualDoublePoleNumeratorCharts S form).finite (h, w) =
        w 0 * N.A.eval h + w 3 * N.B.eval h + w 1 * N.C.eval h + w 2 * N.D.eval h :=
  (actualDoublePoleNumeratorCharts S form).exists_oddNumerator
    (actualDoublePoleNumerator_finite_sign_invariant S hS form hOdd)

#print axioms actualOddDoublePoleNumerator_exists

end

end MumfordUpstream.CubicAmbientTopology
