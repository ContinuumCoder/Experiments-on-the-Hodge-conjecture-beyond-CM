import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! An analytic inverse pair near a point gives smooth charts on a
smaller open domain. -/

namespace Mumford.Cubic

open Set Filter
open scoped Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℂ E] [NormedSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F]

theorem exists_smooth_restriction_of_analytic_chart (c : OpenPartialHomeomorph E F)
    {x : E} (hx : x ∈ c.source)
    (ha : AnalyticAt ℂ (c : E → F) x) (hi : AnalyticAt ℂ (c.symm : F → E) (c x)) :
    ∃ (A : Set E) (hA : IsOpen A), x ∈ (c.restrOpen A hA).source ∧
      ContDiffOn ℝ 2 (c.restrOpen A hA : E → F) (c.restrOpen A hA).source ∧
      ContDiffOn ℝ 2 ((c.restrOpen A hA).symm : F → E) (c.restrOpen A hA).target := by
  have hc := (c.continuousOn x hx).continuousAt (c.open_source.mem_nhds hx)
  have hNear : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ (c : E → F) y ∧
      AnalyticAt ℂ (c.symm : F → E) (c y) :=
    ha.eventually_analyticAt.and (hc.eventually hi.eventually_analyticAt)
  obtain ⟨A,hA,haO,hxA⟩ := mem_nhds_iff.mp hNear
  let d := c.restrOpen A haO
  have hd (y : E) : y ∈ d.source → y ∈ A := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact fun h => h.2
  refine ⟨A,haO,?_,?_,?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hx,hxA⟩
  · intro y hy
    change ContDiffWithinAt ℝ 2 (c : E → F) d.source y
    exact ((hA (hd y hy)).1.contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  · intro y hy
    have hdy : d.symm y ∈ d.source := d.map_target hy
    have hEq : c (d.symm y) = y := d.right_inv hy
    change ContDiffWithinAt ℝ 2 (c.symm : F → E) d.target y
    rw [← hEq]
    exact ((hA (hd _ hdy)).2.contDiffAt.restrict_scalars ℝ).contDiffWithinAt

#print axioms exists_smooth_restriction_of_analytic_chart

end
end Mumford.Cubic
