import MumfordUpstream.CubicBranchRegularSubmersion
import MumfordUpstream.CubicRelativeNewtonChart
import MumfordUpstream.CubicWitnessLineProper
import MumfordUpstream.CubicFamilyHodgeType

/-! Simultaneous geometric data for the proper three-stratum family
on every certified line. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set Topology
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicRelativePurity MumfordUpstream.CubicAmbientSeparation
open MumfordUpstream.CubicAnalyticJets

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev a (q : CubicBranchParameter) (s : ℂ) := branchLineFromWitness q s
private abbrev B (q : CubicBranchParameter) (s : ℂ) := coefficients (a q s).rows (a q s).gamma
private abbrev sectionPoint (q : CubicBranchParameter) (j : Fin 2) (s : ℂ) :=
  movingSectionAmbientPoint (a q s).rows (a q s).gamma j

/-- The two marked graphs are continuous, disjoint, and lie in the
total compact hypersurface. Their coordinates are supplied by the same
relative Newton charts used for Whitney convergence. -/
theorem branchLine_has_Whitney_sections
    (e : EyralOkaIsolatedNewtonWhitneyB)
    {S : Set ℂ} (hS : IsOpen S) (q : CubicBranchParameter)
    (hGood : ∀ s ∈ S, Function.Injective (a q s).points ∧
      (a q s).toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
      cubicProjectiveJacobianLocus (B q s) = range (movingSectionAmbientPoint (a q s).rows (a q s).gamma)) :
    ∃ K : ∀ j : Fin 2, RelativeCubicNewtonChart q S j,
      (∀ j, PolynomialSectionWhitneyB S (K j).equation) ∧
      (∀ j, Continuous fun s : S => sectionPoint q j s.val) ∧
      (∀ s : S, sectionPoint q 0 s.val ≠ sectionPoint q 1 s.val) ∧
      ∀ (s : S) (j : Fin 2), (s,sectionPoint q j s.val) ∈ cubicWitnessLineTotal q S := by
  let _ : T2Space CompactAmbient := compactAmbient_t2Space
  choose K hK using fun j => branchLine_has_relativeCubicNewtonChart e hS q
    (fun s hs => ⟨(hGood s hs).1,(hGood s hs).2.1⟩) j
  refine ⟨K,hK,?_,fun s => movingSectionAmbientPoints_ne (a q s.val).toPlaneParameter,?_⟩
  · intro j
    apply continuous_iff_continuousAt.mpr
    intro s
    have hq : ContinuousAt (fun t : S => (t.val,(0 : Coordinates 5))) s :=
      (continuous_subtype_val.prodMk continuous_const).continuousAt
    have ha : ContinuousAt (fun t : S => (K j).coordinate (t.val,0)) s :=
      ContinuousAt.comp (f := fun t : S => (t.val,(0 : Coordinates 5))) ((K j).analytic s 0).continuousAt hq
    have hParam := (ambientChartParametrization_isOpenEmbedding finiteEChart).continuous.comp
      witnessAffineToAmbientModel.continuous
    apply (hParam.continuousAt.comp ha).congr
    filter_upwards with t
    change ambientChartParametrization finiteEChart (witnessAffineToAmbientModel ((K j).coordinate (t.val,0))) =
      sectionPoint q j t.val
    rw [(K j).center]
    simp [sectionPoint,movingSectionAmbientPoint,movingSectionChart]
  · intro s j
    have hJ := (hGood s.val s.property).2.2
    have hMem : sectionPoint q j s.val ∈ cubicProjectiveJacobianLocus (B q s.val) := hJ.symm ▸ mem_range_self j
    intro chart hChart
    exact ((mem_cubicProjectiveJacobianLocus (B q s.val) (sectionPoint q j s.val)).mp hMem chart hChart).1

/-- The total family satisfies properness independently of its local
Newton analysis. The regular submersion charts and Whitney section
charts are stated on that very same total family. -/
theorem branchLine_proper_WhitneyChart_data
    (e : EyralOkaIsolatedNewtonWhitneyB)
    {S : Set ℂ} (hS : IsOpen S) (q : CubicBranchParameter)
    (hGood : ∀ s ∈ S, Function.Injective (a q s).points ∧
      (a q s).toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
      cubicProjectiveJacobianLocus (B q s) = range (movingSectionAmbientPoint (a q s).rows (a q s).gamma)) :
    IsProperMap (cubicWitnessLineProjection q S) ∧
      (∃ K : ∀ j : Fin 2, RelativeCubicNewtonChart q S j,
        (∀ j, PolynomialSectionWhitneyB S (K j).equation) ∧
        (∀ j, Continuous fun s : S => sectionPoint q j s.val) ∧
        (∀ s : S, sectionPoint q 0 s.val ≠ sectionPoint q 1 s.val) ∧
        ∀ (s : S) (j : Fin 2), (s,sectionPoint q j s.val) ∈ cubicWitnessLineTotal q S) ∧
      ∀ (w : cubicWitnessLineTotal q S), w.val.2 ∉ range (movingSectionAmbientPoint
        (a q w.val.1.val).rows (a q w.val.1.val).gamma) →
        ∃ (b : Bool) (p : Fin 5) (x : ProjectivePatchIndex p → ℂ) (i : ProjectivePatchIndex p)
          (U : OpenPartialHomeomorph (ℂ × (ProjectivePatchIndex p → ℂ)) (ℂ × (ProjectivePatchIndex p → ℂ))),
          projectivePatchMap b p x = w.val.2 ∧ (w.val.1.val,x) ∈ U.source ∧
            AnalyticAt ℂ (U.symm : ℂ × (ProjectivePatchIndex p → ℂ) → ℂ × (ProjectivePatchIndex p → ℂ))
              (U (w.val.1.val,x)) ∧
            ∀ (t : S) (y : ProjectivePatchIndex p → ℂ), (U (t.val,y)).1 = t.val ∧
              ((U (t.val,y)).2 i = 0 ↔ (t,projectivePatchMap b p y) ∈ cubicWitnessLineTotal q S) := by
  have hC (s : ℂ) (hs : s ∈ S) : Function.Injective (a q s).points ∧
      (a q s).toPlaneParameter ∈ certifiedCubicPlaneParameters :=
    ⟨(hGood s hs).1,(hGood s hs).2.1⟩
  refine ⟨branchLine_totalCubic_isProperMap q hC, branchLine_has_Whitney_sections e hS q hGood,?_⟩
  intro w hw
  exact branchLine_regular_has_relativeChart q hC w.val.1 w.val.2 w.property
    ((hGood w.val.1.val w.val.1.property).2.2.symm ▸ hw)

#print axioms branchLine_has_Whitney_sections
#print axioms branchLine_proper_WhitneyChart_data

end
end MumfordUpstream.CubicAmbientTopology
