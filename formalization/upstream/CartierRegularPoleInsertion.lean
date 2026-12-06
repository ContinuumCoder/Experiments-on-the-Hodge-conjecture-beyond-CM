import MumfordUpstream.NormalizedCartierUnitSection
import MumfordUpstream.CartierPoleComplementRestriction

/-! The canonical unit section of the inverse ideal becomes one on
the divisor complement. The usual regular forms thereby sit inside
double-pole forms by a map that is invertible on that complement. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local instance cartierRegularInsertMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X
local instance cartierRegularInsertSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Monoidal.Scheme.Modules.symmetricCategory X
local instance cartierRegularInsertComm (X : Scheme.{0}) :
    ∀ U, IsMulCommutative (X.ringCatSheaf.obj.obj U) := fun U => by
  change IsMulCommutative (X.presheaf.obj U)
  exact IsMulCommutative.of_comm mul_comm

private abbrev S := Invertible.Scheme.Modules.unitObj
private abbrev I {X D : Scheme.{0}} (c : D ⟶ X) := SchemeIdealModule.BundleCycles.schemeIdealModule c
private abbrev P {X D : Scheme.{0}} (c : D ⟶ X) := Dual.Scheme.Modules.dualObj (I c)
private abbrev i {X D : Scheme.{0}} (c : D ⟶ X) := SchemeIdealModule.BundleCycles.schemeIdealModuleInclusion c

variable (Z : Over complexBase) {D : Scheme.{0}} (c : D ⟶ Z.left) [QuasiCompact c]
  (V : Z.left.Opens) (hV : ∀ x : D, c x ∉ V)
  (hI : Invertible.Scheme.Modules.IsInvertible (I c))

include hV in
theorem cartierPoleComplementFrameIso_tautological_app (B : V.toScheme.Opens) :
    let X := Z.left
    let W := V.ι ''ᵁ B
    let j := (TensorSections.monoidalUnitObjIso X).inv ≫ dualSectionOfHom (i c)
    (cartierPoleComplementFrameIso Z c V hV hI).hom.val.app (op B) (j.val.app (op W) (1 : Γ(X,W))) =
      (1 : Γ(V.toScheme,B)) := by
  dsimp only
  rw [dualSectionOfHom_unit_app]
  let X := Z.left
  let R := X.ringCatSheaf
  let W := V.ι ''ᵁ B
  let E := cartierIdealOverComplement Z c V hV hI
  let d := Dual.SheafOfModules.dualOverIsoOfIso R (I c) V E
  let U := V.overEquivalence.symm.functor.obj B
  have h : (Dual.SheafOfModules.restrictOverTrivialization R (I c) V E U).hom = (i c).over W := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro T
    rfl
  have hv := dualOverIso_frame_evaluation (I c) V E U
  change d.hom.val.app (op U) (Dual.SheafOfModules.restrictOverTrivialization R (I c) V E U).hom = _ at hv
  rw [h] at hv
  change (FrameSections.restrictTrivializationOfOverIso (P c) V d).hom.val.app (op B) ((i c).over W) = _
  unfold FrameSections.restrictTrivializationOfOverIso
  simp only [Iso.trans_hom]
  erw [SheafOfModules.comp_val,PresheafOfModules.comp_app,ModuleCat.comp_apply,
    SheafOfModules.comp_val,PresheafOfModules.comp_app,ModuleCat.comp_apply]
  have hOut : (V.ι.appIso B).hom (d.hom.val.app (op U) ((i c).over W)) = (1 : Γ(V.toScheme,B)) := by
    rw [hv,map_one]
  rw [V.ι_appIso] at hOut
  exact hOut

#print axioms cartierPoleComplementFrameIso_tautological_app

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
