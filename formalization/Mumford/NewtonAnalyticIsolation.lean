import Mumford.NewtonMonomialRatios
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-! # Isolated critical points from convenient nondegenerate Newton faces -/

namespace Mumford.Cubic

open Filter Set MvPolynomial
open scoped Topology

noncomputable section

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι]

private theorem eval_monomial_eq (x : ι → ℂ) (a : ι →₀ ℕ) (c : ℂ) :
    eval x (monomial a c) = c * monomialValue x a := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

private theorem logPartial_sum (f : MvPolynomial ι ℂ) (x : ι → ℂ) (i : ι) :
    x i * eval x (pderiv i f) = ∑ a ∈ f.support, (a i : ℂ) * f.coeff a * monomialValue x a := by
  classical
  have hf := congrArg (fun g : MvPolynomial ι ℂ => eval x (X i * pderiv i g)) f.as_sum
  simpa only [map_mul, eval_X, map_sum, Finset.mul_sum, X_mul_pderiv_monomial, eval_monomial_eq,
    map_nsmul, nsmul_eq_mul, map_natCast, mul_assoc] using hf

private theorem logPartial_face_sum (f : MvPolynomial ι ℂ) (w : ι → ℝ) (m : ℝ) (x : ι → ℂ) (i : ι) :
    x i * eval x (pderiv i (weightedHomogeneousComponent w m f)) =
      ∑ a ∈ f.support, (a i : ℂ) * f.coeff a *
        (if Finsupp.weight w a = m then monomialValue x a else 0) := by
  classical
  rw [logPartial_sum, support_weightedHomogeneousComponent, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : Finsupp.weight w a = m <;> simp [coeff_weightedHomogeneousComponent, h]

/-- The sum of the norms of the monomial values from the specified support. -/
def monomialScale (f : MvPolynomial ι ℂ) (x : ι → ℂ) : ℝ :=
  ∑ a ∈ f.support, ‖monomialValue x a‖

private theorem continuous_monomialScale (f : MvPolynomial ι ℂ) : Continuous (monomialScale f) :=
  continuous_finsetSum _ (fun a _ => (continuous_monomialValue a).norm)

private theorem monomialValue_single (x : ι → ℂ) (i : ι) (n : ℕ) :
    monomialValue x (Finsupp.single i n) = x i ^ n := by
  classical
  rw [monomialValue, Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Finsupp.single_eq_of_ne hji]
  · simp

private theorem monomialScale_pos (f : MvPolynomial ι ℂ)
    (hc : ∀ i, ∃ n : ℕ, Finsupp.single i n ∈ f.support) {x : ι → ℂ} (hx : x ≠ 0) :
    0 < monomialScale f x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨n, hn⟩ := hc i
  have hpos : 0 < ‖monomialValue x (Finsupp.single i n)‖ := by
    rw [monomialValue_single]
    exact norm_pos_iff.mpr (pow_ne_zero _ hi)
  exact hpos.trans_le (Finset.single_le_sum (f := fun a => ‖monomialValue x a‖)
    (fun a _ => norm_nonneg _) hn)

private def normalizedGradient (f : MvPolynomial ι ℂ) (x : ι → ℂ) (i : ι) : ℂ :=
  (∑ a ∈ f.support, (a i : ℂ) * f.coeff a * monomialValue x a) / (monomialScale f x : ℂ)

private theorem normalizedGradient_continuousAt (f : MvPolynomial ι ℂ) {x : ι → ℂ}
    (hx : 0 < monomialScale f x) (i : ι) : ContinuousAt (fun y => normalizedGradient f y i) x := by
  have h : Continuous (fun y => ∑ a ∈ f.support, (a i : ℂ) * f.coeff a * monomialValue y a) :=
    continuous_finsetSum _ (fun a _ => continuous_const.mul (continuous_monomialValue a))
  exact h.continuousAt.div (Complex.continuous_ofReal.comp (continuous_monomialScale f)).continuousAt
    (Complex.ofReal_ne_zero.mpr hx.ne')

omit [Fintype ι] in
private theorem dense_complex_torus : Dense {x : ι → ℂ | ∀ i, x i ≠ 0} := by
  have h : {x : ι → ℂ | ∀ i, x i ≠ 0} = Set.pi univ (fun _ : ι => ({(0 : ℂ)} : Set ℂ)ᶜ) := by
    ext x
    simp [Set.mem_pi]
  rw [h]
  exact dense_pi _ (fun _ _ => dense_compl_singleton 0)

private theorem approximate_critical_by_torus (f : MvPolynomial ι ℂ)
    (hc : ∀ i, ∃ n : ℕ, Finsupp.single i n ∈ f.support)
    (hfail : ¬ ∀ᶠ x in 𝓝 (0 : ι → ℂ), (∀ i, eval x (pderiv i f) = 0) → x = 0) :
    ∃ x : ℕ → ι → ℂ, Tendsto x atTop (𝓝 0) ∧ (∀ n i, x n i ≠ 0) ∧
      ∀ i, Tendsto (fun n => normalizedGradient f (x n) i) atTop (𝓝 0) := by
  classical
  have hf : ∃ᶠ x in 𝓝 (0 : ι → ℂ), (∀ i, eval x (pderiv i f) = 0) ∧ x ≠ 0 := by
    change ¬ ∀ᶠ x in 𝓝 (0 : ι → ℂ), ¬ ((∀ i, eval x (pderiv i f) = 0) ∧ x ≠ 0)
    intro h
    apply hfail
    filter_upwards [h] with x hnot hcrit
    by_contra hne
    exact hnot ⟨hcrit, hne⟩
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hchoose (n : ℕ) : ∃ y : ι → ℂ, (∀ i, y i ≠ 0) ∧ ‖y‖ < ε n ∧ ∀ i, ‖normalizedGradient f y i‖ < ε n := by
    obtain ⟨z, ⟨hz, hne⟩, hm⟩ := (hf.and_eventually (Metric.ball_mem_nhds _ (hε n))).exists
    have hzNorm : ‖z‖ < ε n := by simpa [Metric.mem_ball, dist_zero_right] using hm
    let T : Set (ι → ℂ) := {x | ∀ i, x i ≠ 0}
    let : NeBot (𝓝[T] z) := (mem_closure_iff_nhdsWithin_neBot).mp (dense_complex_torus z)
    have hNorm : ∀ᶠ y in 𝓝[T] z, ‖y‖ < ε n :=
      nhdsWithin_le_nhds ((continuous_norm.tendsto z).eventually (Iio_mem_nhds hzNorm))
    have hGrad (i : ι) : ∀ᶠ y in 𝓝[T] z, ‖normalizedGradient f y i‖ < ε n := by
      have hz' : normalizedGradient f z i = 0 := by
        rw [normalizedGradient, ← logPartial_sum, hz i, mul_zero, zero_div]
      have ht := (normalizedGradient_continuousAt f (monomialScale_pos f hc hne) i).tendsto.norm
      rw [hz', norm_zero] at ht
      exact nhdsWithin_le_nhds (ht.eventually (Iio_mem_nhds (hε n)))
    have ht : ∀ᶠ y in 𝓝[T] z, y ∈ T := self_mem_nhdsWithin
    exact (ht.and (hNorm.and (eventually_all.mpr hGrad))).exists
  choose x hx hnorm hgrad using hchoose
  refine ⟨x, ?_, hx, fun i => ?_⟩
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hnorm n).le) he
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hgrad n i).le) he

private theorem sum_norm_normalized_values (f : MvPolynomial ι ℂ) {x : ι → ℂ}
    (hs : 0 < monomialScale f x) :
    (∑ a : f.support, ‖monomialValue x a / (monomialScale f x : ℂ)‖) = 1 := by
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, ← Finset.sum_div]
  rw [Finset.univ_eq_attach, Finset.sum_attach f.support (fun a => ‖monomialValue x a‖)]
  exact div_self hs.ne'

private theorem normalizedValue_le_one (f : MvPolynomial ι ℂ) {x : ι → ℂ}
    (hs : 0 < monomialScale f x) (a : f.support) : ‖monomialValue x a / (monomialScale f x : ℂ)‖ ≤ 1 := by
  have h := Finset.single_le_sum (s := (Finset.univ : Finset f.support))
    (f := fun j : f.support => ‖monomialValue x j / (monomialScale f x : ℂ)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
  rwa [sum_norm_normalized_values f hs] at h

/-- A torus sequence at the origin has a subsequence whose support-normalized
monomial values select one positive-weight face and one limiting torus point. -/
theorem exists_normalized_monomial_face_limit
    (f : MvPolynomial ι ℂ) (x : ℕ → ι → ℂ) (hx : Tendsto x atTop (𝓝 0))
    (htorus : ∀ n i, x n i ≠ 0) (hs : ∀ n, 0 < monomialScale f (x n)) :
    ∃ (φ : ℕ → ℕ) (v₀ : f.support → ℂ) (ref : f.support) (w : ι → ℝ) (y : ι → ℂ),
      StrictMono φ ∧ (∀ a : f.support, Tendsto (fun n => monomialValue (x (φ n)) a /
        (monomialScale f (x (φ n)) : ℂ)) atTop (𝓝 (v₀ a))) ∧ v₀ ref ≠ 0 ∧
      (∀ i, 0 < w i) ∧ (∀ i, y i ≠ 0) ∧
      (∀ a : f.support, v₀ a / v₀ ref = 0 → Finsupp.weight w ref.val < Finsupp.weight w a.val) ∧
      (∀ a : f.support, v₀ a / v₀ ref ≠ 0 → Finsupp.weight w a.val = Finsupp.weight w ref.val ∧
        v₀ a / v₀ ref = monomialValue y a / monomialValue y ref) := by
  classical
  let v (n : ℕ) (a : f.support) : ℂ := monomialValue (x n) a / (monomialScale f (x n) : ℂ)
  let z (n : ℕ) : (f.support → ℂ) × (ι → ℂ) := (v n, fun i => unitPhase (x n i))
  have hclosed (n : ℕ) : z n ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg (by norm_num)).mpr (normalizedValue_le_one f (hs n)),
      (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun i => (norm_unitPhase (htorus n i)).le)⟩
  obtain ⟨z₀, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : (f.support → ℂ) × (ι → ℂ)) 1).tendsto_subseq hclosed
  have hlim₁ : Tendsto (fun n => v (φ n)) atTop (𝓝 z₀.1) := by
    exact (continuous_fst.tendsto z₀).comp hlim
  have hlim₂ : Tendsto (fun n i => unitPhase (x (φ n) i)) atTop (𝓝 z₀.2) := by
    exact (continuous_snd.tendsto z₀).comp hlim
  have hv (a : f.support) : Tendsto (fun n => v (φ n) a) atTop (𝓝 (z₀.1 a)) :=
    tendsto_pi_nhds.mp hlim₁ a
  have hphase (i : ι) : Tendsto (fun n => unitPhase (x (φ n) i)) atTop (𝓝 (z₀.2 i)) :=
    tendsto_pi_nhds.mp hlim₂ i
  have hsum : (∑ a : f.support, ‖z₀.1 a‖) = 1 := by
    apply tendsto_nhds_unique (tendsto_finsetSum _ (fun a _ => (hv a).norm))
    exact tendsto_const_nhds.congr (fun n => (sum_norm_normalized_values f (hs (φ n))).symm)
  obtain ⟨ref, href⟩ : ∃ a : f.support, z₀.1 a ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hsum
  let ratio (a : f.support) : ℂ := z₀.1 a / z₀.1 ref
  have hratio (a : f.support) : Tendsto (fun n => monomialValue (x (φ n)) a / monomialValue (x (φ n)) ref)
      atTop (𝓝 (ratio a)) := by
    apply ((hv a).div (hv ref) href).congr
    intro n
    change (monomialValue (x (φ n)) a / (monomialScale f (x (φ n)) : ℂ)) /
      (monomialValue (x (φ n)) ref / (monomialScale f (x (φ n)) : ℂ)) = _
    exact div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr (hs _).ne') _ _
  obtain ⟨w,y,hw,hy,houtside,hface⟩ := monomial_ratio_limits_expose_face (fun a : f.support => a.val) ref
    (x ∘ φ) (hx.comp hφ.tendsto_atTop) (fun n => htorus (φ n)) ratio hratio z₀.2 hphase
  exact ⟨φ,z₀.1,ref,w,y,hφ,hv,href,hw,hy,houtside,hface⟩

/-- A convenient polynomial with nondegenerate positive-weight Newton
faces has no other critical point near the origin. All gradients in the
statement are the actual complex polynomial gradients. -/
theorem eventually_only_origin_critical_of_newton
    (f : MvPolynomial ι ℂ) (hc : ∀ i, ∃ n : ℕ, Finsupp.single i n ∈ f.support)
    (hnd : ∀ (w : ι → ℝ), (∀ i, 0 < w i) → ∀ a ∈ f.support,
      (∀ b ∈ f.support, Finsupp.weight w a ≤ Finsupp.weight w b) →
      ∀ y : ι → ℂ, (∀ i, y i ≠ 0) →
        ∃ i, eval y (pderiv i (weightedHomogeneousComponent w (Finsupp.weight w a) f)) ≠ 0) :
    ∀ᶠ x in 𝓝 (0 : ι → ℂ), (∀ i, eval x (pderiv i f) = 0) → x = 0 := by
  classical
  by_contra hfail
  obtain ⟨x, hx, htorus, hg⟩ := approximate_critical_by_torus f hc hfail
  have hs (n : ℕ) : 0 < monomialScale f (x n) := by
    by_cases hι : Nonempty ι
    · exact monomialScale_pos f hc (fun h => htorus n hι.some (congrFun h _))
    · exfalso
      apply hfail
      exact Eventually.of_forall fun _ _ => funext fun i => (hι ⟨i⟩).elim
  obtain ⟨φ,v₀,ref,w,y,hφ,hv,-,hw,hy,houtside,hface⟩ :=
    exists_normalized_monomial_face_limit f x hx htorus hs
  let ratio (a : f.support) := v₀ a / v₀ ref
  have hMin (a : ι →₀ ℕ) (ha : a ∈ f.support) : Finsupp.weight w ref.val ≤ Finsupp.weight w a := by
    by_cases h : ratio ⟨a,ha⟩ = 0
    · exact (houtside ⟨a,ha⟩ h).le
    · exact ((hface ⟨a,ha⟩ h).1).ge
  obtain ⟨i,hi⟩ := hnd w hw ref ref.property hMin y hy
  apply hi
  refine (mul_eq_zero.mp (show y i * eval y (pderiv i (weightedHomogeneousComponent w (Finsupp.weight w ref.val) f)) = 0 from ?_)).resolve_left (hy i)
  have hgrad : (∑ a : f.support, (a.val i : ℂ) * f.coeff a * v₀ a) = 0 := by
    apply tendsto_nhds_unique (tendsto_finsetSum _ (fun a _ => tendsto_const_nhds.mul (hv a)))
    apply ((hg i).comp hφ.tendsto_atTop).congr
    intro n
    simp only [Function.comp_apply, normalizedGradient, Finset.univ_eq_attach, ← mul_div_assoc,
      ← Finset.sum_div]
    rw [Finset.sum_attach f.support (fun a => (a i : ℂ) * f.coeff a * monomialValue (x (φ n)) a)]
  have hsumratio : (∑ a : f.support, (a.val i : ℂ) * f.coeff a * ratio a) = 0 := by
    simp only [ratio, ← mul_div_assoc, ← Finset.sum_div, hgrad, zero_div]
  rw [logPartial_face_sum, ← Finset.sum_attach, ← Finset.univ_eq_attach]
  change (∑ a : f.support, (a.val i : ℂ) * f.coeff a *
    (if Finsupp.weight w a.val = Finsupp.weight w ref.val then monomialValue y a else 0)) = 0
  calc
    _ = ∑ a : f.support, ((a.val i : ℂ) * f.coeff a * ratio a) * monomialValue y ref := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : ratio a = 0
      · simp [h, (houtside a h).ne']
      · obtain ⟨ha, hr⟩ := hface a h
        change ratio a = monomialValue y a / monomialValue y ref at hr
        rw [ite_eq_left ha, hr]
        conv_rhs => rw [mul_assoc, div_mul_cancel₀ _ (monomialValue_ne_zero hy _)]
    _ = 0 := by rw [← Finset.sum_mul, hsumratio, zero_mul]

private def gradientOnSupport (s f : MvPolynomial ι ℂ) (x : ι → ℂ) (i : ι) : ℂ :=
  (∑ a ∈ s.support, (a i : ℂ) * f.coeff a * monomialValue x a) / (monomialScale s x : ℂ)

private theorem logPartial_sum_on_support (s f : MvPolynomial ι ℂ) (hf : f.support ⊆ s.support)
    (x : ι → ℂ) (i : ι) :
    x i * eval x (pderiv i f) = ∑ a ∈ s.support, (a i : ℂ) * f.coeff a * monomialValue x a := by
  rw [logPartial_sum]
  apply Finset.sum_subset hf
  intro a _ ha
  have hzero : f.coeff a = 0 := by
    by_contra h
    exact ha (mem_support_iff.mpr h)
  simp [hzero]

private theorem torus_approximation_on_support (s f : MvPolynomial ι ℂ) (hf : f.support ⊆ s.support)
    (x : ι → ℂ) (hx : 0 < monomialScale s x) (hcrit : ∀ i, eval x (pderiv i f) = 0)
    (ε : ℝ) (hε : 0 < ε) : ∃ y : ι → ℂ,
      (∀ i, y i ≠ 0) ∧ dist y x < ε ∧ ∀ i, ‖gradientOnSupport s f y i‖ < ε := by
  let T : Set (ι → ℂ) := {x | ∀ i, x i ≠ 0}
  let : NeBot (𝓝[T] x) := (mem_closure_iff_nhdsWithin_neBot).mp (dense_complex_torus x)
  have hNear : ∀ᶠ y in 𝓝[T] x, dist y x < ε := nhdsWithin_le_nhds (Metric.ball_mem_nhds x hε)
  have hGradient (i : ι) : ∀ᶠ y in 𝓝[T] x, ‖gradientOnSupport s f y i‖ < ε := by
    have h : Continuous (fun y => ∑ a ∈ s.support, (a i : ℂ) * f.coeff a * monomialValue y a) :=
      continuous_finsetSum _ (fun a _ => continuous_const.mul (continuous_monomialValue a))
    have hC : ContinuousAt (fun y => gradientOnSupport s f y i) x :=
      h.continuousAt.div (Complex.continuous_ofReal.comp (continuous_monomialScale s)).continuousAt
        (Complex.ofReal_ne_zero.mpr hx.ne')
    have hZero : gradientOnSupport s f x i = 0 := by
      rw [gradientOnSupport, ← logPartial_sum_on_support s f hf, hcrit i, mul_zero, zero_div]
    have ht := hC.tendsto.norm
    rw [hZero, norm_zero] at ht
    exact nhdsWithin_le_nhds (ht.eventually (Iio_mem_nhds hε))
  have hT : ∀ᶠ y in 𝓝[T] x, y ∈ T := self_mem_nhdsWithin
  exact (hT.and (hNear.and (eventually_all.mpr hGradient))).exists

/-- Critical points of polynomials with convergent coefficients cannot
coalesce with the origin when a common finite support is convenient and
the limiting polynomial has the same lowest weight on every positive
weight. A single auxiliary polynomial specifies the common support. -/
theorem no_coalescence_critical_of_newton_limits
    (s f₀ : MvPolynomial ι ℂ) (hf₀ : f₀.support ⊆ s.support)
    (hc : ∀ i, ∃ n : ℕ, Finsupp.single i n ∈ s.support)
    (hmin : ∀ (w : ι → ℝ), (∀ i, 0 < w i) → ∃ a ∈ f₀.support,
      ∀ b ∈ s.support, Finsupp.weight w a ≤ Finsupp.weight w b)
    (hnd : ∀ (w : ι → ℝ), (∀ i, 0 < w i) → ∀ a ∈ f₀.support,
      (∀ b ∈ f₀.support, Finsupp.weight w a ≤ Finsupp.weight w b) →
      ∀ y : ι → ℂ, (∀ i, y i ≠ 0) →
        ∃ i, eval y (pderiv i (weightedHomogeneousComponent w (Finsupp.weight w a) f₀)) ≠ 0)
    (f : ℕ → MvPolynomial ι ℂ) (hf : ∀ n, (f n).support ⊆ s.support)
    (hcoeff : ∀ a, Tendsto (fun n => (f n).coeff a) atTop (𝓝 (f₀.coeff a)))
    (x : ℕ → ι → ℂ) (hx : Tendsto x atTop (𝓝 0)) (hx₀ : ∀ n, x n ≠ 0)
    (hcrit : ∀ n i, eval (x n) (pderiv i (f n)) = 0) : False := by
  classical
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u huT huD huGrad using fun n => torus_approximation_on_support s (f n) (hf n) (x n)
    (monomialScale_pos s hc (hx₀ n)) (hcrit n) (ε n) (hε n)
  have hu₀ : Tendsto u atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hsum : Tendsto (fun n => ‖x n‖ + ε n) atTop (𝓝 0) := by simpa using hx.norm.add he
    apply squeeze_zero (fun _ => norm_nonneg _) _ hsum
    intro n
    calc
      ‖u n‖ = ‖(u n - x n) + x n‖ := by rw [sub_add_cancel]
      _ ≤ ‖u n - x n‖ + ‖x n‖ := norm_add_le _ _
      _ ≤ ‖x n‖ + ε n := by
        have hd : ‖u n - x n‖ < ε n := by simpa only [dist_eq_norm] using huD n
        calc
          _ ≤ ε n + ‖x n‖ := add_le_add hd.le le_rfl
          _ = ‖x n‖ + ε n := add_comm _ _
  obtain ⟨i₀,-⟩ : ∃ i, x 0 i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx₀ 0 (funext h)
  have hs (n : ℕ) : 0 < monomialScale s (u n) := monomialScale_pos s hc (fun h => huT n i₀ (congrFun h i₀))
  have huG (i : ι) : Tendsto (fun n => gradientOnSupport s (f n) (u n) i) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (huGrad n i).le) he
  obtain ⟨φ,v₀,ref,w,y,hφ,hv,-,hw,hy,houtside,hface⟩ :=
    exists_normalized_monomial_face_limit s u hu₀ huT hs
  let ratio (a : s.support) := v₀ a / v₀ ref
  have hRef (a : ι →₀ ℕ) (ha : a ∈ s.support) : Finsupp.weight w ref.val ≤ Finsupp.weight w a := by
    by_cases h : ratio ⟨a,ha⟩ = 0
    · exact (houtside ⟨a,ha⟩ h).le
    · exact ((hface ⟨a,ha⟩ h).1).ge
  obtain ⟨a,ha,hA⟩ := hmin w hw
  have heq : Finsupp.weight w a = Finsupp.weight w ref.val :=
    le_antisymm (hA _ ref.property) (hRef _ (hf₀ ha))
  obtain ⟨i,hi⟩ := hnd w hw a ha (fun b hb => hA b (hf₀ hb)) y hy
  rw [heq] at hi
  apply hi
  refine (mul_eq_zero.mp (show y i * eval y (pderiv i (weightedHomogeneousComponent w (Finsupp.weight w ref.val) f₀)) = 0 from ?_)).resolve_left (hy i)
  have hgrad : (∑ b : s.support, (b.val i : ℂ) * f₀.coeff b * v₀ b) = 0 := by
    apply tendsto_nhds_unique (tendsto_finsetSum _ (fun (b : s.support) _ =>
      (tendsto_const_nhds.mul ((hcoeff b.val).comp hφ.tendsto_atTop)).mul (hv b)))
    apply ((huG i).comp hφ.tendsto_atTop).congr
    intro n
    simp only [Function.comp_apply, gradientOnSupport, Finset.univ_eq_attach, ← mul_div_assoc, ← Finset.sum_div]
    rw [Finset.sum_attach s.support (fun b => (b i : ℂ) * (f (φ n)).coeff b * monomialValue (u (φ n)) b)]
  have hsRatio : (∑ b : s.support, (b.val i : ℂ) * f₀.coeff b * ratio b) = 0 := by
    simp only [ratio, ← mul_div_assoc, ← Finset.sum_div, hgrad, zero_div]
  rw [logPartial_face_sum]
  have hall : (∑ b ∈ f₀.support, (b i : ℂ) * f₀.coeff b *
      (if Finsupp.weight w b = Finsupp.weight w ref.val then monomialValue y b else 0)) =
    ∑ b ∈ s.support, (b i : ℂ) * f₀.coeff b *
      (if Finsupp.weight w b = Finsupp.weight w ref.val then monomialValue y b else 0) := by
    apply Finset.sum_subset hf₀
    intro b _ hb
    have hz : f₀.coeff b = 0 := by
      by_contra h
      exact hb (mem_support_iff.mpr h)
    simp [hz]
  rw [hall, ← Finset.sum_attach, ← Finset.univ_eq_attach]
  change (∑ b : s.support, (b.val i : ℂ) * f₀.coeff b *
    (if Finsupp.weight w b.val = Finsupp.weight w ref.val then monomialValue y b else 0)) = 0
  calc
    _ = ∑ b : s.support, ((b.val i : ℂ) * f₀.coeff b * ratio b) * monomialValue y ref := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : ratio b = 0
      · simp [h, (houtside b h).ne']
      · obtain ⟨hb, hr⟩ := hface b h
        change ratio b = monomialValue y b / monomialValue y ref at hr
        rw [ite_eq_left hb, hr]
        conv_rhs => rw [mul_assoc, div_mul_cancel₀ _ (monomialValue_ne_zero hy _)]
    _ = 0 := by rw [← Finset.sum_mul, hsRatio, zero_mul]

#print axioms exists_normalized_monomial_face_limit
#print axioms eventually_only_origin_critical_of_newton
#print axioms no_coalescence_critical_of_newton_limits

end

end Mumford.Cubic
