import Mumford.CubicCompactFaces

/-!
# Weighted initial polynomials for the local normal form

The polynomial selected in the case analysis is the actual weighted
homogeneous component of the normalized local expression. Terms of degree
at least five in the four variables other than `z` have strictly larger
weight and do not contribute.
-/

namespace Mumford.Cubic

open Polynomial

noncomputable section

local notation "𝕏" => MvPolynomial.X
local notation "𝒞" => MvPolynomial.C
local notation "∂" => MvPolynomial.pderiv
local notation "initial" => MvPolynomial.weightedHomogeneousComponent

variable {K : Type*} [Field K]

local instance (w : NewtonVariable → ℝ) (m : ℝ) (a : NewtonAxis) :
    Decidable (SelectAxis w m a) :=
  Classical.propDecidable _

/-- The normal form through degree four, with the mixed quartic terms removed. -/
def normalizedLocalPolynomial (κ δ : K) (f : NewtonAxis → K[X]) :
    MvPolynomial NewtonVariable K :=
  𝕏 .z ^ 2 + cubicFaceMonomial κ + 𝒞 δ * 𝕏 .t ^ 4 + ∑ a, axisQuartic a (f a)

private theorem initial_of_weightedHomogeneous
    {w : NewtonVariable → ℝ} (m : ℝ)
    {g : MvPolynomial NewtonVariable K} {n : ℝ} (hg : g.IsWeightedHomogeneous w n) :
    initial w m g = if n = m then g else 0 := by
  classical
  simpa only [eq_comm] using
    MvPolynomial.weightedHomogeneousComponent_of_mem (m := m)
      ((MvPolynomial.mem_weightedHomogeneousSubmodule K w n g).mpr hg)

private theorem weightedHomogeneous_X_pow
    (w : NewtonVariable → ℝ) (i : NewtonVariable) (n : ℕ) :
    ((𝕏 i : MvPolynomial NewtonVariable K) ^ n).IsWeightedHomogeneous w ((n : ℝ) * w i) := by
  simpa only [nsmul_eq_mul] using
    (MvPolynomial.isWeightedHomogeneous_X (R := K) w i).pow n

private theorem initial_axis_monomial {w : NewtonVariable → ℝ} {m : ℝ}
    (hw : NewtonSupportingWeight w m) (a : NewtonAxis) {n : ℕ}
    (hn : 1 ≤ n) (hn' : n ≤ 4) (c : K) :
    initial w m (𝒞 c * 𝕏 a.coordinate ^ n * 𝕏 .t ^ (4 - n)) =
      if SelectAxis w m a ∧ (n = 4 ∨ 4 * w .t = m)
      then 𝒞 c * 𝕏 a.coordinate ^ n * 𝕏 .t ^ (4 - n) else 0 := by
  classical
  have hh := ((weightedHomogeneous_X_pow (K := K) w a.coordinate n).C_mul c).mul
    (weightedHomogeneous_X_pow (K := K) w .t (4 - n))
  rw [initial_of_weightedHomogeneous m hh]
  simp only [hw.axis_term_weight_eq a hn hn']

private theorem initial_axis_quartic {w : NewtonVariable → ℝ} {m : ℝ}
    (hw : NewtonSupportingWeight w m) (f : NewtonAxis → K[X]) (a : NewtonAxis) :
    initial w m (axisQuartic a (f a)) = axisFace f w m a := by
  have h1 := initial_axis_monomial hw a (n := 1) (by decide) (by decide) ((f a).coeff 1)
  have h2 := initial_axis_monomial hw a (n := 2) (by decide) (by decide) ((f a).coeff 2)
  have h3 := initial_axis_monomial hw a (n := 3) (by decide) (by decide) ((f a).coeff 3)
  have h4 := initial_axis_monomial hw a (n := 4) (by decide) (by decide) ((f a).coeff 4)
  norm_num [pow_one, pow_zero, -MvPolynomial.weightedHomogeneousComponent_C_mul] at h1 h2 h3 h4
  simp only [axisQuartic, map_add]
  rw [h1, h2, h3, h4]
  by_cases ha : SelectAxis w m a <;> by_cases ht : 4 * w .t = m <;>
    simp [axisFace, axisQuartic, ha, ht]

theorem initial_normalizedLocalPolynomial {w : NewtonVariable → ℝ} {m : ℝ}
    (hw : NewtonSupportingWeight w m) (κ δ : K) (f : NewtonAxis → K[X]) :
    initial w m (normalizedLocalPolynomial κ δ f) = compactInitialFace κ δ f w m := by
  have hz : ((𝕏 .z : MvPolynomial NewtonVariable K) ^ 2).IsWeightedHomogeneous w (2 * w .z) :=
    weightedHomogeneous_X_pow w .z 2
  have ht : (𝒞 δ * (𝕏 .t : MvPolynomial NewtonVariable K) ^ 4).IsWeightedHomogeneous w (4 * w .t) :=
    (weightedHomogeneous_X_pow w .t 4).C_mul δ
  have hc : (cubicFaceMonomial κ).IsWeightedHomogeneous w (cubicWeight w) := by
    have hp := MvPolynomial.isWeightedHomogeneous_X (R := K) w .p
    have hq := MvPolynomial.isWeightedHomogeneous_X (R := K) w .q
    have hr := MvPolynomial.isWeightedHomogeneous_X (R := K) w .r
    exact ((hp.C_mul κ).mul hq).mul hr
  simp only [normalizedLocalPolynomial, map_add, map_sum, initial_of_weightedHomogeneous _ hz,
    initial_of_weightedHomogeneous _ ht, initial_of_weightedHomogeneous _ hc,
    initial_axis_quartic hw]
  rfl

theorem weight_high_total_degree {w : NewtonVariable → ℝ} {m : ℝ}
    (hw : NewtonSupportingWeight w m) (n : NewtonVariable →₀ ℕ)
    (hz : n .z = 0) (hd : 5 ≤ ∑ i, n i) : m < Finsupp.weight w n := by
  rw [Finsupp.weight_eq_sum]
  simp only [nsmul_eq_mul]
  have hineq : ∑ i, (n i : ℝ) * (m / 4) ≤ ∑ i, (n i : ℝ) * w i := by
    apply Finset.sum_le_sum
    intro i _
    cases i with
    | z => simp [hz]
    | t => exact mul_le_mul_of_nonneg_left (by linarith [hw.tMin]) (by positivity)
    | p =>
      have hp : m ≤ 4 * w .p := hw.axisMin .p
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    | q =>
      have hq : m ≤ 4 * w .q := hw.axisMin .q
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    | r =>
      have hr : m ≤ 4 * w .r := hw.axisMin .r
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [← Finset.sum_mul] at hineq
  have hdeg : (5 : ℝ) ≤ ∑ i, (n i : ℝ) := by exact_mod_cast hd
  nlinarith [mul_le_mul_of_nonneg_right hdeg (show 0 ≤ m / 4 from by linarith [hw.positive]),
    hw.positive]

theorem initial_high_total_degree_eq_zero {w : NewtonVariable → ℝ} {m : ℝ}
    (hw : NewtonSupportingWeight w m) (g : MvPolynomial NewtonVariable K)
    (hg : ∀ n ∈ g.support, n .z = 0 ∧ 5 ≤ ∑ i, n i) :
    initial w m g = 0 := by
  apply MvPolynomial.weightedHomogeneousComponent_eq_zero'
  intro n hn
  exact ne_of_gt (weight_high_total_degree hw n (hg n hn).1 (hg n hn).2)

theorem initial_normalizedLocalPolynomial_add_high_degree {w : NewtonVariable → ℝ} {m : ℝ}
    (hw : NewtonSupportingWeight w m) (κ δ : K) (f : NewtonAxis → K[X])
    (g : MvPolynomial NewtonVariable K)
    (hg : ∀ n ∈ g.support, n .z = 0 ∧ 5 ≤ ∑ i, n i) :
    initial w m (normalizedLocalPolynomial κ δ f + g) = compactInitialFace κ δ f w m := by
  rw [map_add, initial_normalizedLocalPolynomial hw, initial_high_total_degree_eq_zero hw g hg,
    add_zero]

variable [CharZero K]

theorem initial_o0_has_nonzero_partial {w : NewtonVariable → ℝ} {m : ℝ}
    (hw : NewtonSupportingWeight w m) (g : MvPolynomial NewtonVariable K)
    (hg : ∀ n ∈ g.support, n .z = 0 ∧ 5 ≤ ∑ i, n i)
    (x : NewtonVariable → K) (hx : ∀ j, x j ≠ 0) :
    ∃ j, MvPolynomial.eval x (∂ j
      (initial w m (normalizedLocalPolynomial (-1 / 6) (delta0 K) (edge0 K) + g))) ≠ 0 := by
  rw [initial_normalizedLocalPolynomial_add_high_degree hw _ _ _ g hg]
  exact compactInitialFace_o0_has_nonzero_partial hw x hx

theorem initial_o1_has_nonzero_partial {w : NewtonVariable → ℝ} {m : ℝ}
    (hw : NewtonSupportingWeight w m) (g : MvPolynomial NewtonVariable K)
    (hg : ∀ n ∈ g.support, n .z = 0 ∧ 5 ≤ ∑ i, n i)
    (x : NewtonVariable → K) (hx : ∀ j, x j ≠ 0) :
    ∃ j, MvPolynomial.eval x (∂ j
      (initial w m (normalizedLocalPolynomial (4 / 3) (delta1 K) (edge1 K) + g))) ≠ 0 := by
  rw [initial_normalizedLocalPolynomial_add_high_degree hw _ _ _ g hg]
  exact compactInitialFace_o1_has_nonzero_partial hw x hx

end

end Mumford.Cubic
