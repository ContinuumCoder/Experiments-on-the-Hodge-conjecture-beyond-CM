import MumfordUpstream.CyclicPeriodCompactParameterPoints
import MumfordUpstream.CyclicPeriodPunctureLimit

/-! # Filling the finite branch coordinate in the compact normalization -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Filter Function Metric Mumford.Cubic Mumford.CyclicPeriodField Set Topology
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

/-- Each of the actual punctured finite branch coordinates has a continuous
extension across its centre in the specified compact normalization. -/
theorem exists_finiteBranchDiskExtension (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (i : IncidenceIndex) {r : ℝ} (hr : 0 < r)
    (chart : C(finitePuncturedDisk r, unbranchedCover b p))
    (ht : ∀ s, (chart s).val.1 = branchParameter b p i s.val) :
    ∃ g : C((Metric.ball (0 : ℂ) r : Set ℂ), schemeComplexPoints (compactPeriodOver b p hp)),
      (∀ s : finitePuncturedDisk r, g ⟨s.val, s.property.1⟩ = compactPeriodPathInclusion b p hp (chart s)) ∧
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (g ⟨0, mem_ball_self hr⟩) =
        finiteParameterPoint (p i) := by
  classical
  let X := schemeComplexPoints (compactPeriodOver b p hp)
  let : CompactSpace X := compactPeriodPoints_compactSpace b p hp
  let : T2Space X := compactPeriodPoints_t2Space b p hp
  let : T2Space (schemeComplexPoints compactPeriodParameterLine) := compactPeriodParameterLine_t2Space
  let U := finitePuncturedDisk r
  let F (s : U) : X := compactPeriodPathInclusion b p hp (chart s)
  have hF : Continuous F := ((compactPeriodPathInclusion b p hp).hom.continuous).comp chart.continuous
  let x₀ := F (finiteBranchCircle r hr 0)
  let f (s : ℂ) : X := if hs : s ∈ U then F ⟨s, hs⟩ else x₀
  have hf_eq (s : U) : f s.val = F s := dite_eq_left s.property
  have hf : ContinuousOn f U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact hF.congr (fun s => (hf_eq s).symm)
  let V (ε : ℝ) : Set ℂ := ball 0 ε ∩ U
  let l := 𝓝[(U : Set ℂ)] (0 : ℂ)
  have hb : l.HasBasis (fun ε : ℝ => 0 < ε) V := Metric.nhdsWithin_basis_ball
  have hV (ε : ℝ) : V ε = (finitePuncturedDisk (min ε r) : Set ℂ) := by
    ext z
    change (_ ∧ _ ∧ _) ↔ _ ∧ _
    simp only [Metric.mem_ball, lt_min_iff, and_assoc]
  have hC {ε : ℝ} (hε : 0 < ε) : IsPathConnected (V ε) := by
    rw [hV]
    exact finitePuncturedDisk_isPathConnected (lt_min hε hr)
  let : NeBot l := hb.neBot_iff.mpr fun {ε} hε => (hC hε).nonempty
  let q := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
  have hq := schemeComplexPoints.continuous_map (compactPeriodProjectionOver b p hp)
  have hqF (s : U) : q (F s) = finiteParameterPoint (branchParameter b p i s.val) := by
    change schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
      (compactPeriodPathInclusion b p hp (chart s)) = _
    rw [compactPeriodProjection_pathInclusion, ht]
  have hProjectionContinuous : Continuous (fun s : ℂ => finiteParameterPoint (branchParameter b p i s)) :=
    continuous_finiteParameterPoint.comp (continuous_const.add (continuous_id.pow _))
  have hProjectionLimit : Tendsto (q ∘ f) l (𝓝 (finiteParameterPoint (p i))) := by
    have hproj : Tendsto (fun s : ℂ => finiteParameterPoint (branchParameter b p i s)) (𝓝 (0 : ℂ))
        (𝓝 (finiteParameterPoint (branchParameter b p i 0))) := hProjectionContinuous.continuousAt
    rw [branchParameter_at_zero] at hproj
    apply (hproj.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hqF ⟨s, hs⟩).symm.trans (congrArg q (hf_eq ⟨s, hs⟩).symm)
  obtain ⟨y, ⟨hyQ, hyF⟩, _⟩ := existsUnique_limit_of_connected_basis_of_finite_fiber hb hq hProjectionLimit
    (compactPeriodProjection_complexPoints_finite b p hp (finiteParameterPoint (p i))) (fun ε hε =>
      (hC hε).isConnected.isPreconnected.image f (hf.mono inter_subset_right))
  let g := Function.update f 0 y
  have hg : ContinuousOn g (ball 0 r) := (continuousOn_update_iff).mpr ⟨hf, fun _ => hyF⟩
  let G : C((ball (0 : ℂ) r : Set ℂ), X) := ⟨(ball 0 r).domRestrict g,
    continuousOn_iff_continuous_domRestrict.mp hg⟩
  refine ⟨G, ?_, ?_⟩
  · intro s
    change g s.val = F s
    have hne : s.val ≠ 0 := fun h => s.property.2 (mem_singleton_iff.mpr h)
    rw [show g s.val = f s.val from Function.update_of_ne hne y f]
    exact hf_eq s
  · change q (g 0) = _
    rw [show g 0 = y from Function.update_self 0 y f]
    exact hyQ

#print axioms exists_finiteBranchDiskExtension

end

end MumfordUpstream.CyclicPeriodCompactCurve
