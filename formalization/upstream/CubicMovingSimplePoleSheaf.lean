import MumfordUpstream.CubicMovingSimplePoleFrame
import MumfordUpstream.CubicAmbientPoleGluing
import MumfordUpstream.SheafLinearEquivFromCover

/-! The fixed and moving divisors have the same local numerator
transitions for simple-pole four-forms, hence isomorphic sheaves. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Opposite Set
open Mumford.CubicPlaneConfiguration
open MumfordUpstream.ProjectiveHypersurfaceFilteredPoles

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3100000

private def chartOpen (i : AmbientChartIndex) : Opens ambientTop :=
  ⟨(ambientAnalyticChart i).source,(ambientAnalyticChart i).open_source⟩

private theorem chartOpen_cover : iSup chartOpen = ⊤ := by
  ext x
  simp only [Opens.coe_iSup,mem_iUnion,Opens.coe_top,mem_univ,iff_true]
  exact ambientAnalyticCharts_cover x

private abbrev Fixed := ambientPolePresheaf 4 1 ∅
private abbrev Moving (q : CubicPlaneParameter) := polePresheaf (movingCubicDivisorAtlas q) 4 1 ∅
private abbrev V (a : AmbientChartIndex) (W : Opens ambientTop) := chartPreimageOpen a W
private abbrev res := @MumfordUpstream.SheafLinearEquivFromCover.restrict ambientTop

private def localIso (q : CubicPlaneParameter) (a : AmbientChartIndex) (W : Opens ambientTop)
    (hw : W ≤ chartOpen a) : Fixed.obj (op W) ≃ₗ[ℂ] (Moving q).obj (op W) :=
  (localPoleChartLinearEquiv a W hw 4 1).symm.trans (movingSimplePoleChartLinearEquiv q a W hw)

private theorem localIso_natural (q : CubicPlaneParameter) (a : AmbientChartIndex) (W W' : Opens ambientTop)
    (hw : W ≤ chartOpen a) (h : W' ≤ W) (s : Fixed.obj (op W)) :
    res (Moving q) h (localIso q a W hw s) = localIso q a W' (h.trans hw) (res Fixed h s) := by
  let l := localPoleChartLinearEquiv a W hw 4 1
  let l' := localPoleChartLinearEquiv a W' (h.trans hw) 4 1
  let r := movingSimplePoleChartLinearEquiv q a W hw
  let r' := movingSimplePoleChartLinearEquiv q a W' (h.trans hw)
  change restrictPoleSection (movingCubicDivisorAtlas q) 4 1 ∅ h (r (l.symm s)) = r' (l'.symm (res Fixed h s))
  apply r'.symm.injective
  have h₁ := movingSimplePoleChartNumerator_restrict q a W hw h (r (l.symm s))
  have h₂ := localPoleChartNumerator_restrict a W hw 4 1 h s
  change l'.symm (res Fixed h s) = _ at h₂
  change r'.symm (restrictPoleSection (movingCubicDivisorAtlas q) 4 1 ∅ h (r (l.symm s))) = _ at h₁
  change r'.symm (restrictPoleSection (movingCubicDivisorAtlas q) 4 1 ∅ h (r (l.symm s))) =
    r'.symm (r' (l'.symm (res Fixed h s)))
  rw [h₁,h₂,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

private theorem localIso_agree (q : CubicPlaneParameter) (a b : AmbientChartIndex) (W : Opens ambientTop)
    (ha : W ≤ chartOpen a) (hb : W ≤ chartOpen b) (s : Fixed.obj (op W)) :
    localIso q a W ha s = localIso q b W hb s := by
  let l := localPoleChartLinearEquiv a W ha 4 1
  let l' := localPoleChartLinearEquiv b W hb 4 1
  let r := movingSimplePoleChartLinearEquiv q a W ha
  let r' := movingSimplePoleChartLinearEquiv q b W hb
  change r (l.symm s) = r' (l'.symm s)
  apply r'.symm.injective
  have h₁ := movingSimplePoleChartLinearEquiv_transition q a W ha b hb (r (l.symm s))
  have h₂ := localPoleChartLinearEquiv_transition a W ha b hb 4 1 s
  change r'.symm (r (l.symm s)) = localNumeratorTransition a W ha b 4 1 (r.symm (r (l.symm s))) at h₁
  change l'.symm s = localNumeratorTransition a W ha b 4 1 (l.symm s) at h₂
  rw [h₁,h₂,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

/-- Simple-pole four-forms have an isomorphism over the same ambient
space obtained by changing the divisor equation in each chart. -/
def movingSimplePolePresheafIso (q : CubicPlaneParameter) :
    ambientPolePresheaf 4 1 ∅ ≅ polePresheaf (movingCubicDivisorAtlas q) 4 1 ∅ :=
  MumfordUpstream.SheafLinearEquivFromCover.presheafIso chartOpen chartOpen_cover Fixed (Moving q)
    (localIso q) (localIso_natural q) (localIso_agree q)
    (polePresheaf_isSheaf (movingCubicDivisorAtlas q) 4 1 ∅) (ambientPolePresheaf_isSheaf 4 1 ∅)

/-- The isomorphism of simple-pole sheaves for a fixed and a moving divisor. -/
def movingSimplePoleSheafIso (q : CubicPlaneParameter) :
    ambientSimplePoleFourForms ≅ (presheafToSheaf (Opens.grothendieckTopology CompactAmbient) (ModuleCat.{0} ℂ)).obj
      (polePresheaf (movingCubicDivisorAtlas q) 4 1 ∅) :=
  (presheafToSheaf (Opens.grothendieckTopology CompactAmbient) (ModuleCat.{0} ℂ)).mapIso
    (movingSimplePolePresheafIso q)

#print axioms movingSimplePolePresheafIso
#print axioms movingSimplePoleSheafIso

end
end MumfordUpstream.CubicAmbientTopology
