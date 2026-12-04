import Mumford.CubicToricBlowupGluing
import Mumford.CubicToricAmpleCenter

/-! Properness of the Newton chart map, as the actual Rees blowup
with center supported at the Newton origin. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

abbrev ampleBlowupStructure : AmpleBlowupScheme ⟶ ambientNewtonSpace :=
  ReesGrading.Construction.affineBlowupToSpec ampleMonomialIdeal

private theorem chartBaseMap_comp (a : Fin 29) :
    (ampleBlowupChartLift a).comp
      (Blowup.Charts.Construction.blowupChartConstants ampleMonomialIdeal (ampleVertexGenerator a)) =
        ampleChartBaseMap a :=
  RingHom.ext (ampleBlowupChartLift_constants a)

private theorem chartMap_toAmbient (a : Fin 29) :
    (ampleSchemeChartIso a).hom ≫ ampleBlowupVertexOpen a ≫ ampleBlowupStructure =
      faceToAmbientNewtonSpace (maximalFace a) := by
  have h := Blowup.Charts.Construction.affineBlowup_chart_structureMap ampleMonomialIdeal (ampleVertexGenerator a)
  change ampleBlowupVertexOpen a ≫ ampleBlowupStructure = _ at h
  rw [h]
  have hChart : (ampleSchemeChartIso a).hom = Spec.map (CommRingCat.ofHom (ampleBlowupChartLift a)) := rfl
  rw [hChart,← Spec.map_comp,← CommRingCat.ofHom_comp,chartBaseMap_comp]
  rfl

theorem witnessNewtonBlowup_base :
    witnessNewtonBlowupIso.hom ≫ ampleBlowupStructure = witnessNewtonToAmbient := by
  apply witnessNewtonMaximalCover.hom_ext
  intro a
  change Fin 29 at a
  change witnessNewtonFaceOpen (maximalFace a) ≫ witnessNewtonToBlowup ≫ ampleBlowupStructure =
    witnessNewtonFaceOpen (maximalFace a) ≫ witnessNewtonToAmbient
  have hChart : witnessNewtonFaceOpen (maximalFace a) ≫ witnessNewtonToBlowup =
      (ampleSchemeChartIso a).hom ≫ ampleBlowupVertexOpen a :=
    witnessNewtonToBlowup_chart a
  rw [← Category.assoc,hChart,Category.assoc,chartMap_toAmbient,witnessNewtonToAmbient_chart]

instance witnessNewtonToAmbient_isProper : IsProper witnessNewtonToAmbient := by
  rw [← witnessNewtonBlowup_base]
  infer_instance

#print axioms witnessNewtonBlowup_base
#print axioms witnessNewtonToAmbient_isProper

end
end Mumford.Cubic.Toric
