import MumfordUpstream.CyclicPeriodBranchDiskHolomorphic
import MumfordUpstream.IntervalRayCrossingSign
import OAI.AlgebraicGeometry.CycleClass.Geometric.ComplexChartOrientation
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! At a noncentral point, the actual branch disk carries the specified
coordinate orientation to the canonical orientation of the normalization. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Filter Metric Set TopologicalSpace Topology Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Geometric
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalChartMaps.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.ComplexChartOrientation.Cycles
open scoped Manifold Topology

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

local notation "V₀" => (compactPeriodOver b p hp)
local notation "M" => (schemeComplexPoints V₀)
local notation "E" => (RegularSmoothness.NativeModel V₀)

local instance : IsIntegral (V₀).left := compactPeriodCurve_isIntegral b p hp
local instance : Smooth (V₀).hom := by
  cases b
  · exact compactGaussianStructureMap_smooth p hp
  · exact compactEisensteinStructureMap_smooth p hp
local instance : T2Space M := compactPeriodPoints_t2Space b p hp

private abbrev nativeDimension :=
  OAI.AlgebraicGeometry.Betti.AffineDimension.Realization.functionFieldDifferentialDimension (V₀).hom

local notation "n" => (nativeDimension b p hp)

/-- The centered local comparison from the branch disk to the compact
curve carries the actual integral complex orientation class. -/
theorem compactPeriodBranchDisk_localOrientation
    (i : IncidenceIndex) {r : ℝ} (u : C(ball (0 : ℂ) r, M))
    (hOpen : IsOpenEmbedding u)
    (hu : ∀ s : ball (0 : ℂ) r,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u s) =
        finiteParameterPoint (branchParameter b p i s.val))
    (hUnbranched : ∀ s : ball (0 : ℂ) r, s.val ≠ 0 → ∃ x : unbranchedCover b p,
      u s = compactPeriodPathInclusion b p hp x)
    (s : ball (0 : ℂ) r) (hs : s.val ≠ 0) :
    ∃ (e : E ≃L[ℂ] ℂ) (P : OpenPartialHomeomorph E M)
      (h0 : (0 : E) ∈ P.source) (hP : P 0 = u s),
      (∀ z : E, ∀ hz : e z + s.val ∈ ball (0 : ℂ) r, P z = u ⟨e z + s.val,hz⟩) ∧
      (openPartialLocalHomologyIsoTo (X := TopCat.of E) (Y := TopCat.of M)
        P 0 (u s) h0 hP (2 * n)).hom
          ((ComplexLocalTopHomology.Cycles.complexNormalTopLocalHomologyEquiv n).symm 1) =
        complexCanonicalLocalClass (p := n) (u s) := by
  obtain ⟨e,a,ha,hDeriv⟩ := compactPeriodBranchDisk_hasDerivAt_nativeChart b p hp i u hOpen hu hUnbranched s hs
  let B : Opens ℂ := ⟨ball (0 : ℂ) r,isOpen_ball⟩
  have hB : Nonempty B := ⟨s⟩
  let j := B.openPartialHomeomorphSubtypeCoe hB
  let U := hOpen.toOpenPartialHomeomorph u
  let T := (e.toHomeomorph.trans (Homeomorph.addRight s.val)).toOpenPartialHomeomorph
  let P : OpenPartialHomeomorph E M := T.trans (j.symm.trans U)
  have hj (z : B) : j.symm z.val = z :=
    j.left_inv (by rw [Opens.openPartialHomeomorphSubtypeCoe_source]; trivial)
  have hP_formula (z : E) (hz : e z + s.val ∈ B) :
      P z = u ⟨e z + s.val,hz⟩ := by
    change U (j.symm (e z + s.val)) = _
    rw [hj ⟨e z + s.val,hz⟩]
    rfl
  have hsJ : s.val ∈ j.target := j.map_source (by rw [Opens.openPartialHomeomorphSubtypeCoe_source]; trivial)
  have h0 : (0 : E) ∈ P.source := by
    change (0 : E) ∈ T.source ∧ T 0 ∈ (j.symm.trans U).source
    refine ⟨Set.mem_univ _,?_⟩
    change e 0 + s.val ∈ j.target ∧ j.symm (e 0 + s.val) ∈ U.source
    rw [map_zero,zero_add]
    exact ⟨hsJ,Set.mem_univ _⟩
  have hP : P 0 = u s := by
    have h := hP_formula 0 (by
      change e 0 + s.val ∈ ball (0 : ℂ) r
      simpa only [map_zero,zero_add] using s.property)
    exact h.trans (congrArg u (Subtype.ext (by
      change e 0 + s.val = s.val
      rw [map_zero,zero_add])))
  let c := chartAt E (u s)
  let c₀ := CenteredChartTransition.Cycles.centeredLocalChart c (u s)
  have hc₀ : u s ∈ c₀.source := mem_chart_source E _
  have hcZ : c₀ (u s) = 0 := CenteredChartTransition.Cycles.centeredLocalChart_at_point c (u s)
  let F := fun z : ℂ => e (c (compactPeriodBranchDiskGerm b p hp u s z))
  let Φ := fun z : E => e.symm (F (e z + s.val) - F s.val)
  let L₀ : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 a ha)
  let L := e.trans (L₀.trans e.symm)
  have hT : HasFDerivAt (fun z : E => e z + s.val) e.toContinuousLinearMap 0 :=
    e.toContinuousLinearMap.hasFDerivAt.add_const s.val
  have hF : HasFDerivAt F L₀.toContinuousLinearMap (e 0 + s.val) := by
    rw [map_zero,zero_add]
    have hEq : ContinuousLinearMap.toSpanSingleton ℂ a = L₀.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro z
      change z * a = a * z
      exact mul_comm z a
    exact hEq ▸ hDeriv.hasFDerivAt
  have hΦ : HasFDerivAt Φ L.toContinuousLinearMap 0 := by
    have h := e.symm.toContinuousLinearMap.hasFDerivAt.comp 0 ((hF.comp 0 hT).sub_const (F s.val))
    convert h using 1 <;> rfl
  have hs_near : ∀ᶠ z : E in 𝓝 0, e z + s.val ∈ B := by
    have hC : Continuous (fun z : E => e z + s.val) := e.continuous.add continuous_const
    apply hC.continuousAt.eventually
    apply B.isOpen.mem_nhds
    change e 0 + s.val ∈ ball (0 : ℂ) r
    simpa only [map_zero,zero_add] using s.property
  have hEq : Φ =ᶠ[𝓝 0] (P.trans c₀) := by
    filter_upwards [hs_near] with z hz
    rw [OpenPartialHomeomorph.trans_apply, CenteredChartTransition.Cycles.centeredLocalChart_apply, hP_formula z hz]
    change e.symm (e (c (compactPeriodBranchDiskGerm b p hp u s (e z + s.val))) -
      e (c (compactPeriodBranchDiskGerm b p hp u s s.val))) = _
    rw [show compactPeriodBranchDiskGerm b p hp u s (e z + s.val) = u ⟨e z + s.val,hz⟩ from dite_eq_left hz,
      show compactPeriodBranchDiskGerm b p hp u s s.val = u s from dite_eq_left s.property,
      ← map_sub, e.symm_apply_apply]
  have hD := (hΦ.congr_of_eventuallyEq hEq.symm).restrictScalars ℝ
  have hPhi0 : (0 : E) ∈ (P.trans c₀).source := by
    refine ⟨h0,?_⟩
    change P 0 ∈ c₀.source
    rw [hP]
    exact hc₀
  have hPhiZ : (P.trans c₀) 0 = 0 := by rw [OpenPartialHomeomorph.trans_apply,hP,hcZ]
  have hId := ComplexChartLocalAction.Cycles.complexDifferentiableLocalHomologyIsoTo_eq_id
    (P.trans c₀) hPhi0 hPhiZ L hD
  let I := openPartialLocalHomologyIsoTo (X := TopCat.of E) (Y := TopCat.of M)
    P 0 (u s) h0 hP (2 * n)
  let J := complexChartLocalIso c (u s) (mem_chart_source E _) (2 * n)
  have hComp := openPartialLocalHomologyIsoTo_comp (X := TopCat.of E) (Y := TopCat.of M)
    (Z := TopCat.of E) P c₀ 0 (u s) 0 h0 hc₀ hP hcZ (2 * n)
  rw [hId] at hComp
  let z := (ComplexLocalTopHomology.Cycles.complexNormalTopLocalHomologyEquiv n).symm 1
  refine ⟨e,P,h0,hP,hP_formula,?_⟩
  apply J.toLinearEquiv.injective
  change J.hom (I.hom z) = J.hom (complexCanonicalLocalClass (p := n) (u s))
  have hcanon := complexChartLocalIso_canonical c (chart_mem_atlas E _) (u s) (mem_chart_source E _)
  change J.hom (complexCanonicalLocalClass (p := n) (u s)) = z at hcanon
  rw [hcanon]
  exact ConcreteCategory.congr_hom hComp z

/-- The genuine ray-circle comparison is a canonically oriented chart
on the compact curve, with the polar crossing at its origin. -/
theorem compactPeriodBranchDisk_rayCircleOrientation
    (i : IncidenceIndex) {r : ℝ} (u : C(ball (0 : ℂ) r, M))
    (hOpen : IsOpenEmbedding u)
    (hu : ∀ s : ball (0 : ℂ) r,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u s) =
        finiteParameterPoint (branchParameter b p i s.val))
    (hUnbranched : ∀ s : ball (0 : ℂ) r, s.val ≠ 0 → ∃ x : unbranchedCover b p,
      u s = compactPeriodPathInclusion b p hp x)
    (s : ball (0 : ℂ) r) (radius θ : ℝ) (hRadius : 0 < radius)
    (hs : rayCircleCrossingChart radius θ hRadius 0 = s.val) :
    ∃ (e : E ≃L[ℂ] ℂ) (P : OpenPartialHomeomorph E M)
      (h0 : (0 : E) ∈ P.source) (hP : P 0 = u s),
      (∀ z : E, ∀ hz : rayCircleCrossingChart radius θ hRadius (e z) ∈ ball (0 : ℂ) r,
        P z = u ⟨rayCircleCrossingChart radius θ hRadius (e z),hz⟩) ∧
      (openPartialLocalHomologyIsoTo (X := TopCat.of E) (Y := TopCat.of M)
        P 0 (u s) h0 hP (2 * n)).hom
          ((ComplexLocalTopHomology.Cycles.complexNormalTopLocalHomologyEquiv n).symm 1) =
        complexCanonicalLocalClass (p := n) (u s) := by
  let H := rayCircleCrossingChart radius θ hRadius
  have hs' : H 0 = s.val := hs
  obtain ⟨hDeriv,ha⟩ := rayCircleCrossingChart_derivative radius θ hRadius
  have hS : s.val ≠ 0 := by
    rw [← hs,rayCircleCrossingChart_apply,Complex.exp_zero,mul_one]
    exact ha
  obtain ⟨e,Q,hQ₀,hQ,hQformula,hQorientation⟩ :=
    compactPeriodBranchDisk_localOrientation b p hp i u hOpen hu hUnbranched s hS
  let T := (Homeomorph.addRight (-s.val)).trans e.symm.toHomeomorph
  let F := e.toHomeomorph.toOpenPartialHomeomorph.trans (H.transHomeomorph T)
  have hF (z : E) : F z = e.symm (H (e z) - s.val) := by
    change e.symm (H (e z) + -s.val) = _
    rw [sub_eq_add_neg]
  have h₀ : (0 : E) ∈ F.source := by
    change (0 : E) ∈ Set.univ ∧ e 0 ∈ H.source
    rw [map_zero]
    exact ⟨Set.mem_univ _,rayCircleCrossingChart_zero_source radius θ hRadius⟩
  have hZ : F 0 = 0 := by rw [hF,map_zero,hs',sub_self,map_zero]
  let a := deriv H 0
  have ha' : a ≠ 0 := by
    change deriv (rayCircleCrossingChart radius θ hRadius) 0 ≠ 0
    rw [hDeriv.deriv]
    exact ha
  let L₀ : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 a ha')
  let L := e.trans (L₀.trans e.symm)
  have hLin : ContinuousLinearMap.toSpanSingleton ℂ a = L₀.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro z
    change z * a = a * z
    exact mul_comm z a
  have hΦ₀ : HasFDerivAt H L₀.toContinuousLinearMap (e 0) := by
    rw [map_zero, ← hLin]
    apply HasDerivAt.hasFDerivAt
    change HasDerivAt (rayCircleCrossingChart radius θ hRadius)
      (deriv (rayCircleCrossingChart radius θ hRadius) 0) 0
    rw [hDeriv.deriv]
    exact hDeriv
  have hΦ : HasFDerivAt F L.toContinuousLinearMap 0 := by
    have h := e.symm.toContinuousLinearMap.hasFDerivAt.comp 0
      ((hΦ₀.comp 0 e.toContinuousLinearMap.hasFDerivAt).sub_const s.val)
    convert h using 1
    · exact funext hF
    · rfl
  have hId := ComplexChartLocalAction.Cycles.complexDifferentiableLocalHomologyIsoTo_eq_id
    F h₀ hZ L (hΦ.restrictScalars ℝ)
  let P := F.trans Q
  have hP₀ : (0 : E) ∈ P.source := by
    refine ⟨h₀,?_⟩
    change F 0 ∈ Q.source
    rwa [hZ]
  have hP : P 0 = u s := by rw [OpenPartialHomeomorph.trans_apply,hZ,hQ]
  have hComp := openPartialLocalHomologyIsoTo_comp (X := TopCat.of E) (Y := TopCat.of E)
    (Z := TopCat.of M) F Q 0 0 (u s) h₀ hQ₀ hZ hQ (2 * n)
  rw [hId,Category.id_comp] at hComp
  refine ⟨e,P,hP₀,hP,?_,?_⟩
  · intro z hz
    have hEq : e (F z) + s.val = H (e z) := by rw [hF,e.apply_symm_apply,sub_add_cancel]
    have hMem : e (F z) + s.val ∈ ball (0 : ℂ) r := hEq.symm ▸ hz
    change Q (F z) = _
    exact (hQformula (F z) hMem).trans (congrArg u (Subtype.ext hEq))
  · rw [← hComp]
    exact hQorientation

#print axioms compactPeriodBranchDisk_localOrientation
#print axioms compactPeriodBranchDisk_rayCircleOrientation

end

end MumfordUpstream.CyclicPeriodCompactCurve
