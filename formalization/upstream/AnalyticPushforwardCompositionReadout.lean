import MumfordUpstream.AnalyticPushforwardComposition

/-! Composition of analytic module pushforwards acts identically on the
underlying additive section object, including the actual morphism. -/

namespace MumfordUpstream.NativeHolomorphicExteriorPullback

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.ModulePushforwardSquare
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev O (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] :=
  StructureMorphism.analyticHolomorphicStructureSheaf X
private abbrev I {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] (f : X ⟶ Y) :=
  ModulePushforwardSquare.analyticHolomorphicModulePushforward f

variable {X Y Z : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] [IsIntegral Z.left] [Smooth Z.hom]
  (f : X ⟶ Y) (g : Y ⟶ Z) (M : SheafOfModules.{0} (O X))
  (U : Opens (schemeComplexPoints Z))

abbrev analyticModuleAdditiveEvaluation (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom]
    (U : Opens (schemeComplexPoints Z)) : SheafOfModules.{0} (O Z) ⥤ AddCommGrpCat.{0} :=
  SheafOfModules.toSheaf.{0} (O Z) ⋙
    TopCat.Sheaf.forget AddCommGrpCat.{0} (schemeComplexPointsFunctor.obj Z) ⋙
      (evaluation (Opens (schemeComplexPoints Z))ᵒᵖ AddCommGrpCat.{0}).obj (op U)

theorem analyticHolomorphicModulePushforwardCompIso_hom_additive_app :
    (analyticModuleAdditiveEvaluation Z U).map ((analyticHolomorphicModulePushforwardCompIso f g).hom.app M) =
      𝟙 ((analyticModuleAdditiveEvaluation Z U).obj ((I (f ≫ g)).obj M)) := rfl

theorem analyticHolomorphicModulePushforwardCompIso_apply_of_eq
    {A : SheafOfModules.{0} (O Z)}
    (k : A ⟶ (I (f ≫ g)).obj M)
    (l : A ⟶ ((I f) ⋙ (I g)).obj M)
    (e : k = l ≫ (analyticHolomorphicModulePushforwardCompIso f g).hom.app M)
    (s : A.val.obj (op U)) :
    k.val.app (op U) s = l.val.app (op U) s := by
  rw [e]
  exact analyticHolomorphicModulePushforwardCompIso_hom_apply f g M U (l.val.app (op U) s)

theorem analyticHolomorphicModulePushforwardCompIso_apply_composition_of_eq
    {A A' : SheafOfModules.{0} (O Z)}
    (k : A ⟶ A') (k' : A' ⟶ (I (f ≫ g)).obj M)
    (l : A ⟶ ((I f) ⋙ (I g)).obj M)
    (e : k ≫ k' = l ≫ (analyticHolomorphicModulePushforwardCompIso f g).hom.app M)
    (s : A.val.obj (op U)) :
    k'.val.app (op U) (k.val.app (op U) s) = l.val.app (op U) s :=
  analyticHolomorphicModulePushforwardCompIso_apply_of_eq f g M U (k ≫ k') l e s

#print axioms analyticHolomorphicModulePushforwardCompIso_apply_composition_of_eq
#print axioms analyticHolomorphicModulePushforwardCompIso_apply_of_eq
#print axioms analyticHolomorphicModulePushforwardCompIso_hom_additive_app

end
end MumfordUpstream.NativeHolomorphicExteriorPullback
