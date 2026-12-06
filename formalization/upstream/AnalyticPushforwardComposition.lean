import MumfordUpstream.NativeHolomorphicExteriorPullback

/-! Holomorphic module direct image and form pullback commute with composition. -/

namespace MumfordUpstream.NativeHolomorphicExteriorPullback

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.ModulePushforwardSquare
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

variable {X Y Z : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] [IsIntegral Z.left] [Smooth Z.hom] (f : X ⟶ Y) (g : Y ⟶ Z)

private abbrev T (X : Over complexBase) := schemeComplexPoints X
private abbrev O (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] :=
  StructureMorphism.analyticHolomorphicStructureSheaf X
private abbrev G {X Y : Over complexBase} (f : X ⟶ Y) := Opens.map (schemeComplexPointsFunctor.map f)
private abbrev J (X : Over complexBase) := Opens.grothendieckTopology (T X)
private abbrev I {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
  (f : X ⟶ Y) := analyticHolomorphicModulePushforward f

private theorem analyticStructurePullback_comp :
    (analyticHolomorphicStructurePullback g).hom ≫
      Functor.whiskerLeft (G g).op (analyticHolomorphicStructurePullback f).hom =
    (analyticHolomorphicStructurePullback (f ≫ g)).hom := by
  apply NatTrans.ext
  funext U
  apply RingCat.hom_ext
  apply RingHom.ext
  intro s
  apply ContMDiffMap.ext
  intro z
  rfl

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- The canonical composition of native analytic module pushforwards. -/
def analyticHolomorphicModulePushforwardCompIso : I f ⋙ I g ≅ I (f ≫ g) := by
  letI : (G g).IsContinuous (J Z) (J Y) := holomorphicSchemeMapSite_continuous g
  letI : (G f).IsContinuous (J Y) (J X) := holomorphicSchemeMapSite_continuous f
  letI : (G (f ≫ g)).IsContinuous (J Z) (J X) := holomorphicSchemeMapSite_continuous (f ≫ g)
  let hcomp : (G g ⋙ G f).IsContinuous (J Z) (J X) :=
    Functor.isContinuous_comp (G g) (G f) (J Z) (J Y) (J X)
  refine (@SheafOfModules.pushforwardComp _ _ _ _ _ _ (J Z) (J Y) (G g) (O Z) (O Y)
    (holomorphicSchemeMapSite_continuous g) (analyticHolomorphicStructurePullback g)
    (J X) (G f) (O X) (holomorphicSchemeMapSite_continuous f)
    (analyticHolomorphicStructurePullback f)) ≪≫ ?_
  refine @SheafOfModules.pushforwardCongr _ _ _ _ (J Z) (J X) (G g ⋙ G f) (O Z) (O X) hcomp _ _ ?_
  apply Sheaf.hom_ext
  exact analyticStructurePullback_comp f g

theorem analyticHolomorphicModulePushforwardCompIso_hom_apply (M : SheafOfModules (O X))
    (U : Opens (T Z)) (s : (((I f ⋙ I g).obj M).val.obj (op U))) :
    ((analyticHolomorphicModulePushforwardCompIso f g).hom.app M).val.app (op U) s = s := rfl

/-- Comparison on the actual section of the iterated preimage open. -/
theorem holomorphicExteriorToPushforward_comp_apply (U : Opens (T Z)) (q : ℕ)
    (a : Holomorphic.DeRhamComplex.forms (RegularSmoothness.NativeModel Z) U q) :
    (holomorphicExteriorToPushforward (f ≫ g) q).val.app (op U) a =
      (holomorphicExteriorToPushforward f q).val.app (op (preimageOpen g U))
        ((holomorphicExteriorToPushforward g q).val.app (op U) a) := by
  rw [holomorphicExteriorToPushforward_apply, holomorphicExteriorToPushforward_apply,
    holomorphicExteriorToPushforward_apply, ← HolomorphicPullback.pullback_comp]
  rfl

theorem holomorphicExteriorToPushforward_comp (q : ℕ) :
    holomorphicExteriorToPushforward (f ≫ g) q =
      holomorphicExteriorToPushforward g q ≫ (I g).map (holomorphicExteriorToPushforward f q) ≫
        (analyticHolomorphicModulePushforwardCompIso f g).hom.app _ := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro a
  change (holomorphicExteriorToPushforward (f ≫ g) q).val.app U a =
    (holomorphicExteriorToPushforward f q).val.app (op (preimageOpen g U.unop))
      ((holomorphicExteriorToPushforward g q).val.app U a)
  exact holomorphicExteriorToPushforward_comp_apply f g U.unop q a

#print axioms analyticHolomorphicModulePushforwardCompIso_hom_apply
#print axioms holomorphicExteriorToPushforward_comp_apply
#print axioms holomorphicExteriorToPushforward_comp

end
end MumfordUpstream.NativeHolomorphicExteriorPullback
