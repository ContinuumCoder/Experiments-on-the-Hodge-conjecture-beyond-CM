import MumfordUpstream.FiniteProjectionConvexExtension
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-! Lifting a branch-free homotopy on the open interval, with its
ramification endpoints restored on the closed square. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Metric Set Topology Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

private abbrev interiorStrip := (Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
abbrev closedIntervalSquare := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)

private theorem closure_interiorStrip : closure interiorStrip = closedIntervalSquare := by
  rw [closure_prod_eq,closure_Ioo zero_ne_one,isClosed_Icc.closure_eq]

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

/-- The native compact curve lifts a homotopy of the base interval
that avoids every branch point in the open interval for every time.
The extension preserves the original projection at the endpoints. -/
theorem exists_compactPeriod_interval_homotopy_lift
    (H : ℝ × ℝ → ℂ) (hH : Continuous H)
    (hUnbranched : ∀ s ∈ interiorStrip, H s ∉ Set.range p)
    (r : interiorStrip) (x : unbranchedCover b p) (hx : x.val.1 = H r.val) :
    ∃ (F : C(closedIntervalSquare, schemeComplexPoints (compactPeriodOver b p hp)))
      (l : C(interiorStrip,unbranchedCover b p)),
      l r = x ∧
      (∀ s : interiorStrip, F ⟨s.val,⟨Ioo_subset_Icc_self s.property.1,s.property.2⟩⟩ =
        compactPeriodPathInclusion b p hp (l s)) ∧
      (∀ s : closedIntervalSquare, schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
        (F s) = finiteParameterPoint (H s.val)) := by
  let X := schemeComplexPoints (compactPeriodOver b p hp)
  let q := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
  let : CompactSpace X := compactPeriodPoints_compactSpace b p hp
  let : T2Space X := compactPeriodPoints_t2Space b p hp
  let : T2Space (schemeComplexPoints compactPeriodParameterLine) := compactPeriodParameterLine_t2Space
  have hConv : Convex ℝ interiorStrip := (convex_Ioo _ _).prod (convex_Icc _ _)
  let : ContractibleSpace interiorStrip := hConv.contractibleSpace ⟨r.val,r.property⟩
  let : LocallyPathConnectedSpace interiorStrip := hConv.locallyPathConnectedSpace
  let f : C(interiorStrip,unbranchedBase p) :=
    ⟨fun s => ⟨H s.val,hUnbranched s.val s.property⟩,
      (hH.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨l,⟨hl₀,hl⟩,_⟩ := (isCoveringMap_unbranchedProjection b p).existsUnique_continuousMap_lifts
    f r x (Subtype.ext hx)
  let j := compactPeriodPathInclusion b p hp
  classical
  let G (s : ℝ × ℝ) : X := if hh : s ∈ interiorStrip then j (l ⟨s,hh⟩) else j x
  have hG (s : interiorStrip) : G s.val = j (l s) := dif_pos s.property
  have hGC : ContinuousOn G interiorStrip :=
    (continuousOn_iff_continuous_domRestrict).mpr
      ((j.hom.continuous.comp l.continuous).congr (fun s => (hG s).symm))
  have hEq (s : ℝ × ℝ) (hs : s ∈ interiorStrip) : q (G s) = finiteParameterPoint (H s) := by
    rw [hG ⟨s,hs⟩]
    have he := congrArg (fun z : unbranchedBase p => z.val) (congrFun hl ⟨s,hs⟩)
    change (l ⟨s,hs⟩).val.1 = H s at he
    change schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (j (l ⟨s,hs⟩)) = _
    rw [compactPeriodProjection_pathInclusion,he]
  obtain ⟨J,hJ₀,hJ⟩ := exists_finiteProjection_convexExtension q
    (schemeComplexPoints.continuous_map (compactPeriodProjectionOver b p hp))
    (compactPeriodProjection_complexPoints_finite b p hp)
    interiorStrip hConv G hGC (finiteParameterPoint ∘ H)
    (continuous_finiteParameterPoint.comp hH).continuousOn hEq
  let k : C(closedIntervalSquare, closure interiorStrip) :=
    ⟨fun s => ⟨s.val,closure_interiorStrip.symm ▸ s.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  exact ⟨J.comp k,l,hl₀,fun s => (hJ₀ s).trans (hG s),fun s => hJ (k s)⟩

#print axioms exists_compactPeriod_interval_homotopy_lift

/-- A continuous endpoint of the lifted square stays at the same
point when the projected endpoint is constant. -/
theorem compactPeriod_liftedSquare_endpoint_const
    (F : C(closedIntervalSquare, schemeComplexPoints (compactPeriodOver b p hp)))
    (a : unitInterval) (z : schemeComplexPoints compactPeriodParameterLine)
    (hProj : ∀ t : unitInterval,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
        (F ⟨(a.val,t.val),⟨a.property,t.property⟩⟩) = z) (s t : unitInterval) :
    F ⟨(a.val,s.val),⟨a.property,s.property⟩⟩ =
      F ⟨(a.val,t.val),⟨a.property,t.property⟩⟩ := by
  let X := schemeComplexPoints (compactPeriodOver b p hp)
  let : T2Space X := compactPeriodPoints_t2Space b p hp
  let q := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
  let A : Set X := q ⁻¹' {z}
  letI : DiscreteTopology A :=
    isDiscrete_iff_discreteTopology.mp (compactPeriodProjection_complexPoints_finite b p hp z).isDiscrete
  let g : C(unitInterval,A) :=
    ⟨fun t => ⟨F ⟨(a.val,t.val),⟨a.property,t.property⟩⟩,hProj t⟩,
      (F.continuous.comp ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)).subtype_mk _⟩
  have hG := (isPreconnected_range g.continuous).subsingleton
  exact congrArg Subtype.val (hG (mem_range_self s) (mem_range_self t))

#print axioms compactPeriod_liftedSquare_endpoint_const

end

end MumfordUpstream.CyclicPeriodCompactCurve
