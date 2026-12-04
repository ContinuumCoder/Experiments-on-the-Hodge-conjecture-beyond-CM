import Mumford.CyclicPeriodBranchMotionLift
import Mathlib.Algebra.Ring.GeomSum

/-! The global marking and the particular compact root used for the
period integrals coincide after shrinking the parameter neighborhood. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology Set Metric

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem exists_ball_pow_injective (d : ℕ) (hd : d ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ Set.InjOn (fun z : ℂ => z^d) (Metric.ball (1:ℂ) ε) := by
  let G (z : ℂ × ℂ) : ℂ := ∑ i ∈ Finset.range d, z.1^i*z.2^(d-1-i)
  have hG : Continuous G := continuous_finsetSum _ (fun i _ =>
    (continuous_fst.pow _).mul (continuous_snd.pow _))
  have hG₁ : G (1,1) = (d:ℂ) := by simp [G]
  have hNear : ∀ᶠ z in 𝓝 ((1,1):ℂ × ℂ), G z ≠ 0 :=
    hG.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds (by
      rw [hG₁]
      change (d:ℂ) ≠ 0
      exact_mod_cast hd))
  obtain ⟨ε,hε,hU⟩ := Metric.eventually_nhds_iff.mp hNear
  refine ⟨ε,hε,?_⟩
  intro x hx y hy he
  have h : G (x,y) ≠ 0 := hU (by
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨Metric.mem_ball.mp hx,Metric.mem_ball.mp hy⟩)
  have hg : G (x,y)*(x-y) = 0 := (geom_sum₂_mul x y d).trans (sub_eq_zero.mpr he)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_left h)

/-- A common topological marking of the actual unbranched curves agrees
with the prior analytic path transport on the entire compact base set.
No choice of a different root on a disconnected path set is needed. -/
theorem eventually_branchCoverMarking_agrees_on_compact {E : Type*} [NormedAddCommGroup E]
    (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (P : E → IncidenceIndex → ℂ) (hP : ContinuousAt P 0) (hP₀ : P 0 = p)
    (K : Set ℂ) (hK : IsCompact K) (hAvoid : K ⊆ (range p)ᶜ)
    (δ : ℝ) (hδ : 0 < δ) (u : E × ℂ → ℂ)
    (hU : ContinuousOn u (Metric.ball (0:E) δ ×ˢ K)) (hOne : ∀ t ∈ K, u (0,t) = 1)
    (hRoot : ∀ e ∈ Metric.ball (0:E) δ, ∀ t ∈ K, u (e,t)^b.coverDegree *
      (coverBranchPolynomial b p).eval t = (coverBranchPolynomial b (P e)).eval t) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ e in 𝓝 (0:E), ∃ (Φ : ℂ ≃ₜ ℂ) (v : ℂ → ℂ),
      (∀ t ∈ K, Φ t = t ∧ v t = u (e,t)) ∧ Continuous v ∧ (∀ i, Φ (p i) = P e i) ∧
      (∀ i t, dist t (p i) ≤ r → Φ t = t+(P e i-p i)) ∧
      (∀ t, (∀ i, 2*r ≤ dist t (p i)) → Φ t = t) ∧
      (∀ t, v t ≠ 0 ∧ v t ^ b.coverDegree * (coverBranchPolynomial b p).eval t =
        (coverBranchPolynomial b (P e)).eval (Φ t)) ∧
      (∃ H : unbranchedCover b p ≃ₜ unbranchedCover b (P e),
        ∀ z, (H z).val = (Φ z.val.1,v z.val.1*z.val.2)) ∧
      ∃ f : ℂ → ℂ, AnalyticAt ℂ f 1 ∧ f 1 = 1 ∧
        ∀ t, v t = f (∏ i : IncidenceIndex, (branchMotionRatio p (P e) Φ i t)^branchExponent b i) := by
  obtain ⟨ε,hε,hInj⟩ := exists_ball_pow_injective b.coverDegree b.coverDegree_ne_zero
  obtain ⟨r,hr,hMark⟩ := eventually_exists_branch_homeomorph_and_cover_lift_near_one b p hp K hK hAvoid ε hε
  have hParam : Tendsto P (𝓝 (0:E)) (𝓝 p) := hP₀ ▸ hP.tendsto
  have hComp (t : ℂ) (ht : t ∈ K) : (coverBranchPolynomial b p).eval t ≠ 0 :=
    unbranched_coverEvaluation_ne_zero b p t (hAvoid ht)
  have hUniform : ∀ᶠ e in 𝓝 (0:E), ∀ t ∈ K, dist (u (e,t)) 1 < ε := by
    obtain ⟨V,hV,hClose⟩ := hK.mem_uniformity_of_prod (f := fun e t => u (e,t)) hU
      (Metric.mem_ball_self hδ) (dist_mem_uniformity hε)
    rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds (0:E) hδ)] at hV
    filter_upwards [hV] with e he t ht
    simpa only [Set.mem_ofPred_eq,hOne t ht] using hClose e he t ht
  refine ⟨r,hr,?_⟩
  filter_upwards [hParam.eventually hMark,hUniform,Metric.ball_mem_nhds (0:E) hδ] with e he hClose heB
  obtain ⟨Φ,v,hFix,hPoint,hv,hTranslate,hOutside,hVClose,hV,hH,hF⟩ := he
  refine ⟨Φ,v,?_,hv,hPoint,hTranslate,hOutside,hV,hH,hF⟩
  intro t ht
  refine ⟨hFix t ht,hInj (Metric.mem_ball.mpr (hVClose t)) (Metric.mem_ball.mpr (hClose t ht)) ?_⟩
  apply mul_right_cancel₀ (hComp t ht)
  exact ((hV t).2.trans (congrArg (fun t => (coverBranchPolynomial b (P e)).eval t) (hFix t ht))).trans
    (hRoot e heB t ht).symm

#print axioms eventually_branchCoverMarking_agrees_on_compact

end

end Mumford.CyclicPeriodField
