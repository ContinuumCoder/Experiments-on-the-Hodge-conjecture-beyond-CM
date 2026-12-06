import MumfordUpstream.CubicWitnessGlobalOrdinaryPole
import MumfordUpstream.CubicWitnessPivotTopVolume
import MumfordUpstream.CubicWitnessFinitePivotCentres
import MumfordUpstream.HolomorphicPointCoefficientVanishing
import MumfordUpstream.CubicWitnessFinitePoleGluing

/-! The two native evaluations of the ordinary numerator enforce the
two analytic point conditions on the global top pole. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Set
open CubicAlgebraicAmbient CubicAmbientTopology CubicProjectiveTopology CubicCompactPivotChart
open AlgebraicExteriorModuleSheaf OAI.AlgebraicGeometry.Comparison.Betti Open
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private abbrev Z := compactAmbientSchemeOver
private abbrev a := finiteEChart
private abbrev U : Z.left.affineOpens := ambientPivotAffineOpen a.1 a.2
private abbrev V := chartPreimageOpen a witnessFiniteAnalyticOpen
private abbrev W := witnessPivotAnalyticDomain a
private abbrev P := witnessOriginalNativeDoublePoleModule
private abbrev S : Set AmbientModel := ambientChartParametrization a ⁻¹' singularSupport

def witnessNativePoleCentreCoordinate : Γ(P,U.1) →ₗ[Γ(Z.left,U.1)] Γ(Z.left,U.1) :=
  (witnessPivotTopVolumeCoordinate a).toLinearMap.comp (witnessOriginalNativePivotSectionNumerator a).toLinearMap

private theorem point_is_centre (x : W) (hx : x.val ∈ S) :
    ∃ k : Fin 2, (witnessPivotAnalyticMap a x).val.left = witnessOriginalCentrePoint k := by
  obtain ⟨z,hz,hzx⟩ := hx
  have h : ∃ k : Fin 2, z = compactWitnessSingularPoint k := by
    have h : z = compactWitnessPoint0 ∨ z = compactWitnessPoint1 := by
      simpa only [compactWitnessPoints,mem_insert_iff,mem_singleton_iff] using hz
    exact h.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
  obtain ⟨k,rfl⟩ := h
  refine ⟨k,?_⟩
  change (ambientPivotAnalyticOpenMap a x.val).val.left = witnessOriginalCentrePoint k
  rw [ambientPivotAnalyticOpenMap_val,← hzx]
  exact witnessAmbientCentre_native k

def WitnessNativePoleCentreCondition (s : Γ(P,⊤)) : Prop :=
  ∀ (k : Fin 2) (p : AffineIsoEvaluation.analyticOpen Z U.1), p.val.left = witnessOriginalCentrePoint k →
    AffineIsoEvaluation.sectionEvaluationOn Z U.1 (witnessNativePoleCentreCoordinate
      (P.val.map (homOfLE le_top).op s)) p = 0

theorem witnessNativePoleCentreCondition_vanishes (s : Γ(P,⊤)) (hc : WitnessNativePoleCentreCondition s) :
    witnessOriginalPivotNumerator a (witnessRawPivotNumerator s a) ∈ vanishingFormsOnOpen 5 S W := by
  let Q := vanishingFormsOnOpen 5 S W
  let w := witnessRawPivotNumerator s a
  let e := witnessPivotTopVolumeCoordinate a
  change ((150 : ℂ)^2) • Holomorphic.HolomorphicPullback.pullback (witnessPivotAnalyticMap a)
    (witnessPivotAnalyticMap_contMDiff a) 5 (exteriorHolomorphicReadout Z U.1 5 w) ∈ Q
  apply Q.smul_mem
  intro x hx
  obtain ⟨k,hk⟩ := point_is_centre x hx
  let p := witnessPivotAnalyticMap a x
  have he : AffineIsoEvaluation.sectionEvaluationOn Z U.1 (e w) p = 0 := hc k p hk
  have hz := exteriorHolomorphicReadout_point_zero_of_linearCoordinate Z U.1 5 e w p he
  exact holomorphicPullback_point_zero (witnessPivotAnalyticMap a) (witnessPivotAnalyticMap_contMDiff a) 5
    (exteriorHolomorphicReadout Z U.1 5 w) x hz

private theorem finiteRestriction_le : V ≤ W := fun _ _ => trivial

def witnessNativeConstrainedPole (s : Γ(P,⊤)) (hc : WitnessNativePoleCentreCondition s) : WitnessGlobalDoublePoleForms := by
  let z := witnessOriginalNativeGlobalOrdinaryPole s
  let η := witnessOriginalPivotNumerator a (witnessRawPivotNumerator s a)
  have hη : ambientPoleChartPullback a 5 ⊤ W le_rfl z.val = affinePoleOnOpen a 5 2 W η :=
    witnessOriginalNativeGlobalOrdinaryPole_chart_fraction s a
  let η' : vanishingFormsOnOpen 5 S V := ⟨holomorphicOpenRestriction finiteRestriction_le 5 η,
    vanishingFormsOnOpen_restrict 5 S finiteRestriction_le ⟨η,witnessNativePoleCentreCondition_vanishes s hc⟩⟩
  exact witnessConstrainedPoleOfFiniteChartNumerator z η hη η' rfl

theorem witnessNativeConstrainedPole_val (s : Γ(P,⊤)) (hc : WitnessNativePoleCentreCondition s) :
    (witnessNativeConstrainedPole s hc).val = witnessOriginalNativeGlobalHolomorphic s := rfl

#print axioms witnessNativeConstrainedPole
#print axioms witnessNativeConstrainedPole_val

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
