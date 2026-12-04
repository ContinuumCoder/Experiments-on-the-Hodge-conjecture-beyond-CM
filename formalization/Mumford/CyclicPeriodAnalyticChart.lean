import Mumford.CyclicPeriodAnalyticPotential

/-! Every point of the unbranched analytic curve lies in an actual
holomorphic branch chart with its chosen covering value. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology Set Metric

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem exists_unbranchedAnalyticDisk_through (b : CoverType) (p : IncidenceIndex → ℂ)
    (x : unbranchedCover b p) :
    ∃ D : UnbranchedAnalyticDisk b p, D.point D.center (Metric.mem_ball_self D.radius_pos) = x := by
  let t₀ := x.val.1
  let y₀ := x.val.2
  have hCover : y₀^b.coverDegree = (coverBranchPolynomial b p).eval t₀ := x.property.2
  have hF₀ := unbranched_coverEvaluation_ne_zero b p t₀ x.property.1
  obtain ⟨u,hu,hu₀,hEq⟩ := exists_analytic_nth_root_at (fun t => (coverBranchPolynomial b p).eval t)
    t₀ b.coverDegree (polynomial_eval_analyticAt _ _) hF₀ (Nat.pos_of_ne_zero b.coverDegree_ne_zero)
  let v (t : ℂ) := (y₀/u t₀)*u t
  have hv : AnalyticAt ℂ v t₀ := analyticAt_const.mul hu
  have hv₀ : v t₀ = y₀ := div_mul_cancel₀ _ hu₀
  have hFactor : (y₀/u t₀)^b.coverDegree = 1 := by
    rw [div_pow,hCover,hEq.self_of_nhds,div_self hF₀]
  have hVEq : ∀ᶠ t in 𝓝 t₀, (v t)^b.coverDegree = (coverBranchPolynomial b p).eval t := by
    filter_upwards [hEq] with t ht
    change ((y₀/u t₀)*u t)^b.coverDegree = _
    rw [mul_pow,hFactor,one_mul,ht]
  have hB : ∀ᶠ t in 𝓝 t₀, t ∉ Set.range p :=
    (Set.finite_range p).isClosed.isOpen_compl.mem_nhds x.property.1
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp (hv.eventually_analyticAt.and (hB.and hVEq))
  let D : UnbranchedAnalyticDisk b p :=
    { center := t₀
      radius := r
      radius_pos := hr
      root := v
      root_analytic := fun t ht => (he (Metric.mem_ball.mp ht)).1
      avoids_branches := fun t ht => (he (Metric.mem_ball.mp ht)).2.1
      covering_eq := fun t ht => (he (Metric.mem_ball.mp ht)).2.2 }
  refine ⟨D,?_⟩
  apply Subtype.ext
  exact Prod.ext rfl hv₀

#print axioms exists_unbranchedAnalyticDisk_through

end

end Mumford.CyclicPeriodField
