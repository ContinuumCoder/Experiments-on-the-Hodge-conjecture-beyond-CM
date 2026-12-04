import OAI.AlgebraicGeometry.SheafCohomology.Projective.PullbackTensorMonoidal
import OAI.AlgebraicGeometry.Comparison.Betti.Module.SheafificationRestriction

/-! Restriction to an open subscheme commutes with module sheafification,
and the comparison preserves the canonical unit on sections. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.Comparison.Betti.Module
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.AlgebraicGeometry.SheafCohomology.Projective.PullbackTensorMonoidal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {X Y : Scheme.{0}} (f : Y ⟶ X) [IsOpenImmersion f]

abbrev openPresheafModulesRestrict : X.PresheafOfModules ⥤ Y.PresheafOfModules :=
  PresheafOfModules.pushforward (PullbackTensorMonoidal.Scheme.Modules.restrictRingHom f)

private abbrev sh (X : Scheme.{0}) := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
private abbrev shAdj (X : Scheme.{0}) := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)

private def openModuleRingMap : Y.ringCatSheaf ⟶
    (f.opensFunctor.sheafPushforwardContinuous RingCat.{0}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj X.ringCatSheaf :=
  ⟨PullbackTensorMonoidal.Scheme.Modules.restrictRingHom f⟩

/-- The sheafified restriction is the actual restriction of the
sheafification, with the map induced by the native sheafification unit. -/
def restrictModuleSheafificationIso (P : X.PresheafOfModules) :
    (sh Y).obj ((openPresheafModulesRestrict f).obj P) ≅
      (Scheme.Modules.restrictFunctor f).obj ((sh X).obj P) :=
  SheafificationRestriction.sheafificationRestrictionIso (openModuleRingMap f) P

theorem restrictModuleSheafificationIso_unit (P : X.PresheafOfModules) :
    (shAdj Y).unit.app ((openPresheafModulesRestrict f).obj P) ≫
      (restrictModuleSheafificationIso f P).hom.val =
    (openPresheafModulesRestrict f).map ((shAdj X).unit.app P) := by
  let Q := (openPresheafModulesRestrict f).obj P
  let e := restrictModuleSheafificationIso f P
  have h : (shAdj Y).homEquiv Q _ e.hom = (openPresheafModulesRestrict f).map ((shAdj X).unit.app P) :=
    (PresheafOfModules.sheafificationHomEquiv (𝟙 Y.ringCatSheaf.obj)).apply_symm_apply _
  exact ((shAdj Y).homEquiv_unit Q _ e.hom).symm.trans h

#print axioms restrictModuleSheafificationIso
#print axioms restrictModuleSheafificationIso_unit

end
end MumfordUpstream
