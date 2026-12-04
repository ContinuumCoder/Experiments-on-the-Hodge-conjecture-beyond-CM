import Mumford.CyclicPeriodProjectivization
import Mathlib.Topology.Baire.CompleteMetrizable

/-! A nonempty period-ratio open contains a point with no linear relation
over any prescribed countable coefficient field. -/

namespace Mumford.CyclicPeriodField

open Set

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {K : Type*} [Field K] (e : K →+* ℂ) {n : ℕ}

/-- An affine relation written with a homogeneous coefficient vector. -/
def periodRatioAffineForm (a : Fin (n + 1) → K) (y : Fin n → ℂ) : ℂ :=
  e (a 0) + ∑ j : Fin n, e (a j.succ) * y j

private theorem continuous_periodRatioAffineForm (a : Fin (n + 1) → K) :
    Continuous (periodRatioAffineForm e a) := by
  unfold periodRatioAffineForm
  fun_prop

private theorem periodRatioAffineForm_add_single (a : Fin (n + 1) → K)
    (x : Fin n → ℂ) (i : Fin n) (t : ℂ) :
    periodRatioAffineForm e a (x + t • Pi.single i 1) =
      periodRatioAffineForm e a x + e (a i.succ) * t := by
  simp only [periodRatioAffineForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, add_assoc]
  have hsum : (∑ j : Fin n, e (a j.succ) * (t * (Pi.single i 1 : Fin n → ℂ) j)) =
      e (a i.succ) * t := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [hsum]

private theorem dense_nonzeroPeriodRatioAffineForm (a : Fin (n + 1) → K) (ha : a ≠ 0) :
    Dense {y | periodRatioAffineForm e a y ≠ 0} := by
  classical
  rw [dense_iff_inter_open]
  intro V hV hVne
  obtain ⟨x, hx⟩ := hVne
  by_cases h0 : periodRatioAffineForm e a x = 0
  · have hTail : ∃ i : Fin n, a i.succ ≠ 0 := by
      by_contra ht
      push Not at ht
      have hconst : e (a 0) = 0 := by
        simpa [periodRatioAffineForm, ht] using h0
      have ha0 : a 0 = 0 := (map_eq_zero_iff _ e.injective).mp hconst
      exact ha (funext (fun i => Fin.cases ha0 ht i))
    obtain ⟨i, hi⟩ := hTail
    let w (t : ℂ) : Fin n → ℂ := x + t • Pi.single i 1
    have hw : Continuous w := by unfold w; fun_prop
    have hw0 : w 0 = x := by simp [w]
    have hV0 : (0 : ℂ) ∈ w ⁻¹' V := by simpa only [mem_preimage, hw0] using hx
    obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp ((hV.preimage hw).mem_nhds hV0)
    let t : ℂ := (δ / 2 : ℝ)
    have ht : t ∈ Metric.ball (0 : ℂ) δ := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp only [t]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith
    have ht0 : t ≠ 0 := by
      dsimp only [t]
      exact_mod_cast (show (δ / 2 : ℝ) ≠ 0 by positivity)
    refine ⟨w t, hs ht, ?_⟩
    change periodRatioAffineForm e a (x + t • Pi.single i 1) ≠ 0
    rw [periodRatioAffineForm_add_single, h0, zero_add]
    exact mul_ne_zero ((map_ne_zero_iff _ e.injective).mpr hi) ht0
  · exact ⟨x, hx, h0⟩

/-- Every nonempty open set of finite complex ratio coordinates contains
a point outside all nonzero affine hyperplanes over the coefficient field. -/
theorem exists_open_periodRatios_avoid_coefficients [Countable K]
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, ∀ a : Fin (n + 1) → K, periodRatioAffineForm e a y = 0 → a = 0 := by
  classical
  let A := {a : Fin (n + 1) → K // a ≠ 0}
  let S (a : A) : Set (Fin n → ℂ) := {y | periodRatioAffineForm e a.val y ≠ 0}
  have hOpen (a : A) : IsOpen (S a) :=
    isOpen_ne.preimage (continuous_periodRatioAffineForm e a.val)
  have hDense (a : A) : Dense (S a) :=
    dense_nonzeroPeriodRatioAffineForm e a.val a.property
  have hd : Dense (⋂ a : A, S a) := dense_iInter_of_isOpen hOpen hDense
  obtain ⟨y, hy, hAll⟩ := dense_iff_inter_open.mp hd U hU hne
  refine ⟨y, hy, fun a ha => ?_⟩
  by_contra han
  exact (mem_iInter.mp hAll ⟨a,han⟩) ha

/-- A normalized vector that avoids the affine hyperplanes has no
homogeneous linear relation over the coefficient field. -/
theorem sum_periodCoefficients_eq_zero_imp {y : Fin n → ℂ}
    (hy : ∀ a : Fin (n + 1) → K, periodRatioAffineForm e a y = 0 → a = 0)
    (v : Fin (n + 1) → ℂ) (h0 : v 0 ≠ 0)
    (hRatio : normalizedPeriodRatios (fun (_ : Fin n → ℂ) => v) 0 = y)
    (a : Fin (n + 1) → K) (ha : ∑ j : Fin (n + 1), e (a j) * v j = 0) :
    a = 0 := by
  apply hy a
  have hp := congrArg (fun z : ℂ => z * (v 0)⁻¹) ha
  rw [Fin.sum_univ_succ, add_mul, Finset.sum_mul, zero_mul] at hp
  simp only [mul_assoc, mul_inv_cancel₀ h0, mul_one] at hp
  rw [← hRatio]
  simpa only [periodRatioAffineForm, normalizedPeriodRatios, div_eq_mul_inv] using hp

#print axioms exists_open_periodRatios_avoid_coefficients
#print axioms sum_periodCoefficients_eq_zero_imp

end

end Mumford.CyclicPeriodField
