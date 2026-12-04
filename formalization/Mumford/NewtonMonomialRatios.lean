import Mumford.NewtonLogarithmicFace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! # Monomial ratios at a Newton face -/

namespace Mumford.Cubic

open Filter Set
open scoped Topology

noncomputable section

set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι]

/-- The value of the monomial with exponent `a` at a complex point. -/
def monomialValue (x : ι → ℂ) (a : ι →₀ ℕ) : ℂ := ∏ i, x i ^ a i

theorem monomialValue_ne_zero {x : ι → ℂ} (hx : ∀ i, x i ≠ 0) (a : ι →₀ ℕ) :
    monomialValue x a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx i)

theorem continuous_monomialValue (a : ι →₀ ℕ) : Continuous (fun x => monomialValue x a) :=
  continuous_finsetProd _ fun i _ => (continuous_apply i).pow _

/-- The phase of a nonzero input. -/
def unitPhase (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

theorem norm_unitPhase {z : ℂ} (hz : z ≠ 0) : ‖unitPhase z‖ = 1 := by
  simp [unitPhase, norm_ne_zero_iff.mpr hz]

private theorem weight_difference (a b : ι →₀ ℕ) (w : ι → ℝ) :
    exponentDot (fun i => (a i : ℝ) - b i) w = Finsupp.weight w a - Finsupp.weight w b := by
  rw [Finsupp.weight_eq_sum, Finsupp.weight_eq_sum]
  simp [exponentDot, sub_mul, Finset.sum_sub_distrib, nsmul_eq_mul]

private theorem weight_negative_log {x : ι → ℂ} (hx : ∀ i, x i ≠ 0) (a : ι →₀ ℕ) :
    Finsupp.weight (fun i => -Real.log ‖x i‖) a = -Real.log ‖monomialValue x a‖ := by
  rw [Finsupp.weight_eq_sum, monomialValue, norm_prod]
  simp only [norm_pow]
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (norm_ne_zero_iff.mpr (hx i)))]
  simp [Real.log_pow, nsmul_eq_mul, Finset.sum_neg_distrib]

private theorem weight_negative_log_ratio {x : ι → ℂ} (hx : ∀ i, x i ≠ 0) (a b : ι →₀ ℕ) :
    exponentDot (fun i => (a i : ℝ) - b i) (fun i => -Real.log ‖x i‖) =
      -Real.log ‖monomialValue x a / monomialValue x b‖ := by
  rw [weight_difference, weight_negative_log hx, weight_negative_log hx, norm_div,
    Real.log_div (norm_ne_zero_iff.mpr (monomialValue_ne_zero hx a))
      (norm_ne_zero_iff.mpr (monomialValue_ne_zero hx b))]
  ring

private theorem negative_log_norm_diverges {f : ℕ → ℂ}
    (hf : Tendsto f atTop (𝓝 0)) (hn : ∀ n, f n ≠ 0) :
    Tendsto (fun n => -Real.log ‖f n‖) atTop atTop := by
  have h : Tendsto (fun n => ‖f n‖) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hf.norm,
      Eventually.of_forall fun n => norm_pos_iff.mpr (hn n)⟩
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h)

private theorem monomialValue_mul_exp (a : ι →₀ ℕ) (x : ι → ℂ) (w : ι → ℝ) :
    monomialValue (fun i => x i * (Real.exp (-w i) : ℂ)) a =
      monomialValue x a * (Real.exp (-Finsupp.weight w a) : ℂ) := by
  simp only [monomialValue, mul_pow, Finset.prod_mul_distrib]
  congr 1
  rw [Finsupp.weight_eq_sum, ← Finset.sum_neg_distrib, Real.exp_sum, Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
  simp [nsmul_eq_mul]

private theorem torus_point_from_phase (x : ℂ) (hx : x ≠ 0) (v : ℝ) :
    unitPhase x * (Real.exp (-v) : ℂ) * (Real.exp (-(-Real.log ‖x‖ - v)) : ℂ) = x := by
  rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
    show -v + -(-Real.log ‖x‖ - v) = Real.log ‖x‖ by ring,
    Real.exp_log (norm_pos_iff.mpr hx), unitPhase, div_mul_cancel₀]
  exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)

/-- Simultaneous limits of monomial ratios determine a genuine positive
supporting weight. On the exposed face they are the monomial ratios of
one torus point. The phase limit retains the complex, rather than just
absolute, ratios. -/
theorem monomial_ratio_limits_expose_face
    {J : Type*} [Fintype J] (exponent : J → ι →₀ ℕ) (ref : J)
    (x : ℕ → ι → ℂ) (hx : Tendsto x atTop (𝓝 0)) (htorus : ∀ n i, x n i ≠ 0)
    (ratio : J → ℂ)
    (hratio : ∀ j, Tendsto (fun n => monomialValue (x n) (exponent j) /
      monomialValue (x n) (exponent ref)) atTop (𝓝 (ratio j)))
    (phase : ι → ℂ) (hphase : ∀ i, Tendsto (fun n => unitPhase (x n i)) atTop (𝓝 (phase i))) :
    ∃ (w : ι → ℝ) (y : ι → ℂ), (∀ i, 0 < w i) ∧ (∀ i, y i ≠ 0) ∧
      (∀ j, ratio j = 0 → Finsupp.weight w (exponent ref) < Finsupp.weight w (exponent j)) ∧
      (∀ j, ratio j ≠ 0 → Finsupp.weight w (exponent j) = Finsupp.weight w (exponent ref) ∧
        ratio j = monomialValue y (exponent j) / monomialValue y (exponent ref)) := by
  classical
  let face : Set J := {j | ratio j ≠ 0}
  let d (j : J) (i : ι) : ℝ := (exponent j i : ℝ) - exponent ref i
  let logs (n : ℕ) (i : ι) : ℝ := -Real.log ‖x n i‖
  let values (j : face) : ℝ := -Real.log ‖ratio j‖
  have hc (i : ι) : Tendsto (fun n => logs n i) atTop atTop :=
    negative_log_norm_diverges (tendsto_pi_nhds.mp hx i) (fun n => htorus n i)
  have hF (j : face) : Tendsto (fun n => exponentDot (d j) (logs n)) atTop (𝓝 (values j)) := by
    simp only [d, logs, values, weight_negative_log_ratio (htorus _)]
    exact (((Real.continuousAt_log (norm_ne_zero_iff.mpr j.property)).tendsto.comp (hratio j).norm).neg)
  have hO (j : J) (hj : j ∉ face) : Tendsto (fun n => exponentDot (d j) (logs n)) atTop atTop := by
    simp only [d, logs, weight_negative_log_ratio (htorus _)]
    have he : ratio j = 0 := not_not.mp hj
    have hr := hratio j
    rw [he] at hr
    exact negative_log_norm_diverges hr
      (fun n => div_ne_zero (monomialValue_ne_zero (htorus n) _) (monomialValue_ne_zero (htorus n) _))
  obtain ⟨correction, limit, hlim, -, hsame, hev⟩ := exists_logarithmic_face_correction d face logs values hc hF hO
  let yₙ (n : ℕ) (i : ι) := unitPhase (x n i) * (Real.exp (-correction n i) : ℂ)
  let y (i : ι) := phase i * (Real.exp (-limit i) : ℂ)
  have hy : Tendsto yₙ atTop (𝓝 y) := tendsto_pi_nhds.mpr fun i =>
    (hphase i).mul ((Complex.continuous_ofReal.tendsto _).comp (((tendsto_pi_nhds.mp hlim) i).neg.rexp))
  have hyz (i : ι) : y i ≠ 0 := by
    have he : ‖phase i‖ = 1 := tendsto_nhds_unique (hphase i).norm (tendsto_const_nhds.congr fun n => (norm_unitPhase (htorus n i)).symm)
    have hph : phase i ≠ 0 := by
      intro h
      rw [h, norm_zero] at he
      exact zero_ne_one he
    exact mul_ne_zero hph (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
  have hreflection (n : ℕ) : x n = fun i => yₙ n i * (Real.exp (-(logs n i - correction n i)) : ℂ) := by
    funext i
    exact (torus_point_from_phase (x n i) (htorus n i) (correction n i)).symm
  have hR (j : face) (n : ℕ) : monomialValue (x n) (exponent j) / monomialValue (x n) (exponent ref) =
      monomialValue (yₙ n) (exponent j) / monomialValue (yₙ n) (exponent ref) := by
    have hw : Finsupp.weight (logs n - correction n) (exponent j) =
        Finsupp.weight (logs n - correction n) (exponent ref) := by
      simpa only [d, weight_difference, sub_eq_zero] using hsame n j
    have hm (a : ι →₀ ℕ) : monomialValue (x n) a =
        monomialValue (yₙ n) a * (Real.exp (-Finsupp.weight (logs n - correction n) a) : ℂ) :=
      (congrArg (fun v => monomialValue v a) (hreflection n)).trans
        (monomialValue_mul_exp a (yₙ n) (logs n - correction n))
    rw [hm (exponent j), hm (exponent ref), hw,
      mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))]
  have htarget (j : face) : ratio j = monomialValue y (exponent j) / monomialValue y (exponent ref) := by
    apply tendsto_nhds_unique (hratio j)
    exact (((continuous_monomialValue (exponent j)).tendsto y).comp hy).div
      (((continuous_monomialValue (exponent ref)).tendsto y).comp hy) (monomialValue_ne_zero hyz _) |>.congr
        (fun n => (hR j n).symm)
  obtain ⟨n, hp, ho⟩ := hev.exists
  refine ⟨logs n - correction n, y, hp, hyz, fun j hj => ?_, fun j hj => ⟨?_, htarget ⟨j,hj⟩⟩⟩
  · have hh := ho j (show j ∉ face from fun h => h hj)
    simpa only [d, weight_difference, sub_pos] using hh
  · simpa only [d, weight_difference, sub_eq_zero] using hsame n ⟨j,hj⟩

#print axioms monomial_ratio_limits_expose_face

end

end Mumford.Cubic
