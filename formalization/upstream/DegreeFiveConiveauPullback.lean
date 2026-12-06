import MumfordUpstream.CurveCorrespondencePullback
import MumfordUpstream.Mumford1969LeraySupportAssembly
import MumfordUpstream.CurveCorrespondenceSupport

/-! In degree five on fivefolds, curve generation makes coniveau
functorial under pullback. Pulling back a curve correspondence pulls
back its algebraic kernel along the product of the curve and the map. -/

namespace Mumford.Mumford1969LeraySupportAssembly

open AlgebraicGeometry CategoryTheory OAI.AlgebraicGeometry
open Mumford.Betti
open Mumford.Coniveau (geometricConiveau)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private theorem pullback_curveForward_mem_coniveau_two {C X Y : Variety}
    (Z : CurveCorrespondence C Y) (hX : X.complexDimension = 5)
    (f : X.toOver ⟶ Y.toOver) (a : C.rationalCohomology 1) :
    pullback f 5 (Z.forward a) ∈ geometricConiveau X 2 5 := by
  obtain ⟨κ,z,hκ,h⟩ := exists_curveCorrespondence_graphTransfer Z Z.targetDimension hX hX
    (𝟙 Y.toOver) f (𝟙 X.toOver)
  let Z' := nativeCurveCycle Z.curveDimension hX z
  have he : Z'.forward a = κ • pullback f 5 (Z.forward a) := by
    have ha := DFunLike.congr_fun h a
    simpa only [Z', LinearMap.smul_apply, LinearMap.comp_apply, pushforward_id] using ha
  have hx := Z'.forward_mem_coniveau_two (projectiveMap_isProper Z'.second) a
  have hS := (geometricConiveau X 2 5).smul_mem κ⁻¹ hx
  rwa [he, inv_smul_smul₀ hκ] at hS

/-- The coniveau preservation needed by the degree-five compact trace
follows from the algebraic curve generators on its target. -/
theorem geometricConiveau_five_pullback_of_curveGeneration {X Y : Variety}
    (f : X.toOver ⟶ Y.toOver) (hX : X.complexDimension = 5) (hG : DegreeFiveCurveGeneration Y)
    {b : Y.rationalCohomology 5} (hb : b ∈ geometricConiveau Y 2 5) :
    pullback f 5 b ∈ geometricConiveau X 2 5 := by
  obtain ⟨r,C,Z,h⟩ := hG
  obtain ⟨a,rfl⟩ := h hb
  simp only [sumForward, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
  exact Submodule.sum_mem _ (fun i _ => pullback_curveForward_mem_coniveau_two (Z i) hX f (a i))

#print axioms geometricConiveau_five_pullback_of_curveGeneration

end

end Mumford.Mumford1969LeraySupportAssembly
