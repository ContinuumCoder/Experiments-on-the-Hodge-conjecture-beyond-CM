import Mumford.CyclicPeriodBranchMotionLift
import Mumford.CyclicPeriodCompactChartDomains

/-! Finite ramification chart coordinates are compatible with the
explicit movement of the base. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology Set Metric

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- The same local parameter over a moved finite branch point gives
actual points on both cyclic equations. Each unit extends across the
branch point, and moving a deck translate uses the same formula. -/
theorem branchChart_transport_preserves_parameter (b : CoverType)
    (p q : IncidenceIndex → ℂ) (hp : Function.Injective p) (Φ v : ℂ → ℂ)
    (hv : Continuous v) {r : ℝ} (hr : 0 < r)
    (hTranslate : ∀ i t, dist t (p i) ≤ r → Φ t = t+(q i-p i))
    (hV : ∀ t, v t ≠ 0 ∧ v t ^ b.coverDegree * (coverBranchPolynomial b p).eval t =
      (coverBranchPolynomial b q).eval (Φ t)) (i : IncidenceIndex) :
    ∃ A B : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ ContinuousAt B 0 ∧ A 0 ≠ 0 ∧ B 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝[≠] (0:ℂ),
        let t := branchParameter b p i s
        let t' := branchParameter b q i s
        Φ t = t' ∧ B s = v t*A s ∧ ∀ ζ : ℂ, ζ^b.coverDegree = 1 →
          (ζ*(s*A s))^b.coverDegree = (coverBranchPolynomial b p).eval t ∧
          (ζ*(s*B s))^b.coverDegree = (coverBranchPolynomial b q).eval t' := by
  obtain ⟨a,ha,ha₀,hRoot⟩ := exists_finite_primitive_chart b p hp i
  let T := branchParameter b p i
  let A (s : ℂ) := a (T s)
  let B (s : ℂ) := v (T s)*A s
  have hT₀ : T 0 = p i := branchParameter_at_zero b p i
  have hT : AnalyticAt ℂ T 0 := analyticAt_const.add (analyticAt_id.pow _)
  have hA : AnalyticAt ℂ A 0 := ha.comp_of_eq hT hT₀
  have hB : ContinuousAt B 0 := (hv.continuousAt.comp hT.continuousAt).mul hA.continuousAt
  have hSmall : ∀ᶠ s in 𝓝 (0:ℂ), T s ∈ Metric.ball (p i) r := by
    have ht : Metric.ball (p i) r ∈ 𝓝 (T 0) := by
      rw [hT₀]
      exact Metric.ball_mem_nhds _ hr
    exact hT.continuousAt.preimage_mem_nhds ht
  refine ⟨A,B,hA,hB,by simpa only [A,hT₀] using ha₀,
    mul_ne_zero (hV (T 0)).1 (by simpa only [A,hT₀] using ha₀),?_⟩
  filter_upwards [hRoot,hSmall.filter_mono nhdsWithin_le_nhds] with s hs hm
  dsimp only
  have hΦ : Φ (T s) = branchParameter b q i s := by
    rw [hTranslate i (T s) (Metric.mem_ball.mp hm).le]
    change p i+s^ramificationIndex b i+(q i-p i) = q i+s^ramificationIndex b i
    ring
  refine ⟨hΦ,rfl,fun ζ hζ => ⟨?_,?_⟩⟩
  · rw [mul_pow,hζ,one_mul]
    exact hs.2
  · rw [mul_pow,hζ,one_mul]
    have he : s*B s = v (T s)*(s*A s) := by change s*(v (T s)*A s) = _; ring
    rw [he,mul_pow,hs.2,←hΦ]
    exact (hV (T s)).2

/-- In reciprocal coordinates the normalized branch ratio has an
explicit expression that is regular at the origin. -/
theorem branchMotionRatio_reciprocal (p q : IncidenceIndex → ℂ) (Φ : ℂ → ℂ)
    (i : IncidenceIndex) (s : ℂ) (hs : s ≠ 0) (hBranch : s⁻¹ ≠ p i)
    (hΦ : Φ s⁻¹ = s⁻¹) :
    branchMotionRatio p q Φ i s⁻¹ = (1-q i*s)/(1-p i*s) := by
  simp only [branchMotionRatio,ite_eq_right hBranch,hΦ]
  have h (x : ℂ) : s⁻¹-x = (1-x*s)/s := by field_simp [hs]
  rw [h (q i),h (p i),div_div_div_cancel_right₀ hs]

#print axioms branchChart_transport_preserves_parameter
#print axioms branchMotionRatio_reciprocal

end

end Mumford.CyclicPeriodField
