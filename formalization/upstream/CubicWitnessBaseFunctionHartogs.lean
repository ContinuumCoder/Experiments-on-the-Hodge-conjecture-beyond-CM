import MumfordUpstream.CubicWitnessFiniteHartogs
import MumfordUpstream.ModuleHartogsRestriction
import MumfordUpstream.ModuleOpenHartogsTransport
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles
import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.LineBundleQuasicoherent

/-! Hartogs for functions on each open of the affine witness chart. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite
open CubicAlgebraicAmbient Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

private abbrev S := Spec (CommRingCat.of NewtonAmbientRing)
private abbrev j := witnessFiniteAffineEmbedding
private abbrev U := j ⁻¹ᵁ witnessModelOutside
private abbrev unit (X : Scheme.{0}) : X.Modules := Line.Bundles.structureModule X

private theorem witnessAffineFunctions_hartogs :
    IsIso ((Scheme.Modules.restrictAdjunction U.ι).unit.app (unit S)) := by
  let : (unit S).IsQuasicoherent :=
    OAI.ArithmeticGeometry.OrdinaryLocus.Openness.LineBundleQuasicoherent.Construction.isQuasicoherent_of_isLineBundle _
      (OAI.ArithmeticGeometry.OrdinaryLocus.Openness.LineBundle.Construction.isLineBundle_structureSheaf S)
  let : ((unit S).restrict U.ι).IsQuasicoherent := inferInstance
  apply moduleRestrictionUnit_isIso_of_affine_hartogs U (unit S)
  exact witnessFiniteAffine_hartogs

theorem witnessCompactFunctions_hartogs_on_finite (V : cubicAmbientScheme.Opens)
    (hV : V ≤ j.opensRange) :
    Function.Bijective (cubicAmbientScheme.presheaf.map
      (homOfLE (inf_le_right : witnessModelOutside ⊓ V ≤ V)).op) := by
  let P : cubicAmbientScheme.Modules := unit cubicAmbientScheme
  let e : P.restrict j ≅ unit S :=
    (Scheme.Modules.restrictFunctorIsoPullback j).app P ≪≫ Line.Bundles.structureModulePullbackIso j
  let : IsIso ((Scheme.Modules.restrictAdjunction U.ι).unit.app (unit S)) :=
    witnessAffineFunctions_hartogs
  let : IsIso ((Scheme.Modules.restrictAdjunction U.ι).unit.app (P.restrict j)) :=
    moduleRestrict_unit_isIso_of_iso U e
  let W := j ⁻¹ᵁ V
  have hW : j ''ᵁ W = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf,inf_eq_right.mpr hV]
  have hb := (moduleRestrict_unit_application_bijective_iff U (P.restrict j) W).mp
    (ConcreteCategory.bijective_of_isIso ((SheafOfModules.evaluation S.ringCatSheaf (op W)).map
      ((Scheme.Modules.restrictAdjunction U.ι).unit.app (P.restrict j))))
  have h := moduleRestriction_bijective_of_openImage j witnessModelOutside P W hb
  rw [hW] at h
  exact h

#print axioms witnessCompactFunctions_hartogs_on_finite

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
