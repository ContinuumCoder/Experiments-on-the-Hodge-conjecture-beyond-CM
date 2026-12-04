import Mumford.CyclicPeriodBranchChartTransport
import Mathlib.Analysis.Normed.Field.Lemmas

/-! The global cyclic-root marking extends through the reciprocal chart
at infinity by an analytic unit with value one. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology Set Metric

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- The root of the actual compactly supported branch-motion ratio has
an analytic extension in the normalized coordinate `s = 1/t`. The
same parameter and the same deck label give the lifted target chart. -/
theorem infinityChart_transport_preserves_parameter (b : CoverType) (p q : IncidenceIndex → ℂ)
    (Φ v f : ℂ → ℂ) (hf : AnalyticAt ℂ f 1) (hf₁ : f 1 = 1)
    (hForm : ∀ t, v t = f (∏ i : IncidenceIndex, (branchMotionRatio p q Φ i t)^branchExponent b i))
    {r : ℝ} (hr : 0 < r) (hOutside : ∀ t, (∀ i, 2*r ≤ dist t (p i)) → Φ t = t)
    (hV : ∀ t, v t ≠ 0 ∧ v t ^ b.coverDegree * (coverBranchPolynomial b p).eval t =
      (coverBranchPolynomial b q).eval (Φ t)) :
    ∃ V A B : ℂ → ℂ, AnalyticAt ℂ V 0 ∧ V 0 = 1 ∧ AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ B 0 ∧
      A 0 = B 0 ∧ A 0 ≠ 0 ∧ ∀ᶠ s in 𝓝[≠] (0:ℂ),
        Φ s⁻¹ = s⁻¹ ∧ V s = v s⁻¹ ∧ B s = v s⁻¹*A s ∧ ∀ ζ : ℂ, ζ^b.coverDegree = 1 →
          (ζ*(A s/s^2))^b.coverDegree = (coverBranchPolynomial b p).eval s⁻¹ ∧
          (ζ*(B s/s^2))^b.coverDegree = (coverBranchPolynomial b q).eval s⁻¹ := by
  obtain ⟨A,hA,hA₀,hAeq,_,_⟩ := exists_infinity_parametrization b p
  let G (s : ℂ) := ∏ i : IncidenceIndex, ((1-q i*s)/(1-p i*s))^branchExponent b i
  let V := f ∘ G
  let B (s : ℂ) := V s*A s
  have hG₀ : G 0 = 1 := by simp [G]
  have hG : AnalyticAt ℂ G 0 := by
    classical
    let g (i : IncidenceIndex) (s : ℂ) := ((1-q i*s)/(1-p i*s))^branchExponent b i
    have hg (I : Finset IncidenceIndex) : AnalyticAt ℂ (fun s : ℂ => ∏ i ∈ I,g i s) 0 := by
      induction I using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) 0)
      | insert i I hi ih =>
        simp only [Finset.prod_insert hi]
        have hNum : AnalyticAt ℂ (fun s : ℂ => 1-q i*s) 0 :=
          analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
        have hDen : AnalyticAt ℂ (fun s : ℂ => 1-p i*s) 0 :=
          analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
        exact ((hNum.div hDen (by simp)).pow _).mul ih
    exact hg Finset.univ
  have hVA : AnalyticAt ℂ V 0 := hf.comp_of_eq hG hG₀
  have hV₀ : V 0 = 1 := by simp [V,hG₀,hf₁]
  have hFar : ∀ᶠ s : ℂ in 𝓝[≠] (0:ℂ), ∀ i, 2*r+‖p i‖+1 ≤ ‖s⁻¹‖ := by
    apply Filter.eventually_all.mpr
    intro i
    exact (Filter.tendsto_atTop.1 tendsto_norm_inv_nhdsNE_zero_atTop) _
  have hNe : ∀ᶠ s : ℂ in 𝓝[≠] (0:ℂ), s ≠ 0 := self_mem_nhdsWithin
  refine ⟨V,A,B,hVA,hV₀,hA,hVA.mul hA,by simp [B,hV₀],hA₀,?_⟩
  filter_upwards [hAeq,hFar,hNe] with s hsA hsFar hs
  have hdist (i : IncidenceIndex) : 2*r+1 ≤ dist s⁻¹ (p i) := by
    have ht := dist_triangle s⁻¹ (p i) 0
    rw [dist_zero_right,dist_zero_right] at ht
    linarith [hsFar i]
  have hΦ : Φ s⁻¹ = s⁻¹ := hOutside _ (fun i => by linarith [hdist i])
  have hRatio (i : IncidenceIndex) : branchMotionRatio p q Φ i s⁻¹ = (1-q i*s)/(1-p i*s) :=
    branchMotionRatio_reciprocal p q Φ i s hs (by intro e; have h := hdist i; rw [e,dist_self] at h; linarith) hΦ
  have hVs : V s = v s⁻¹ := by
    rw [hForm]
    change f (G s) = f _
    unfold G
    simp only [hRatio]
  refine ⟨hΦ,hVs,by change V s*A s = _; rw [hVs],fun ζ hζ => ⟨?_,?_⟩⟩
  · rwa [mul_pow,hζ,one_mul]
  · have he : B s/s^2 = v s⁻¹*(A s/s^2) := by
      change (V s*A s)/s^2 = _
      rw [hVs,mul_div_assoc]
    rw [mul_pow,hζ,one_mul,he,mul_pow,hsA]
    have hh := (hV s⁻¹).2
    rw [hΦ] at hh
    exact hh

#print axioms infinityChart_transport_preserves_parameter

end

end Mumford.CyclicPeriodField
