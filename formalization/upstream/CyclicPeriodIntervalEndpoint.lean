import MumfordUpstream.CyclicPeriodCompactBranchDisk

/-! A lifted interval has a unique limit at each missing endpoint
in the actual compact normalization. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Filter Metric Set Topology Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

/-- A continuous lift of the open interval whose projection extends
has a unique limit above either prescribed endpoint. The map outside
the interval does not enter the restriction filter. -/
theorem compactPeriod_interval_endpoint_limit {a d e : ℝ} (had : a < d) (he : e = a ∨ e = d)
    (t : ℝ → ℂ) (ht : ContinuousAt t e)
    (f : ℝ → schemeComplexPoints (compactPeriodOver b p hp))
    (hf : ContinuousOn f (Ioo a d))
    (hProj : ∀ s ∈ Ioo a d, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (f s) =
      finiteParameterPoint (t s)) :
    ∃! y, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) y = finiteParameterPoint (t e) ∧
      Tendsto f (𝓝[Ioo a d] e) (𝓝 y) := by
  let X := schemeComplexPoints (compactPeriodOver b p hp)
  let : CompactSpace X := compactPeriodPoints_compactSpace b p hp
  let : T2Space X := compactPeriodPoints_t2Space b p hp
  let : T2Space (schemeComplexPoints compactPeriodParameterLine) := compactPeriodParameterLine_t2Space
  let q := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
  let l := 𝓝[Ioo a d] e
  have hCl : e ∈ closure (Ioo a d) := by
    rw [closure_Ioo had.ne]
    rcases he with rfl | rfl <;> simp [had.le]
  let : NeBot l := mem_closure_iff_nhdsWithin_neBot.mp hCl
  have hBasis : l.HasBasis (fun ε : ℝ => 0 < ε) (fun ε => ball e ε ∩ Ioo a d) :=
    Metric.nhdsWithin_basis_ball
  have hT : Tendsto (q ∘ f) l (𝓝 (finiteParameterPoint (t e))) := by
    apply ((continuous_finiteParameterPoint.continuousAt.comp ht).mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hProj s hs).symm
  exact existsUnique_limit_of_connected_basis_of_finite_fiber hBasis
    (schemeComplexPoints.continuous_map (compactPeriodProjectionOver b p hp)) hT
      (compactPeriodProjection_complexPoints_finite b p hp (finiteParameterPoint (t e)))
      (fun ε _ => ((convex_ball e ε).inter (convex_Ioo a d)).isPreconnected.image f (hf.mono inter_subset_right))

#print axioms compactPeriod_interval_endpoint_limit

end

end MumfordUpstream.CyclicPeriodCompactCurve
