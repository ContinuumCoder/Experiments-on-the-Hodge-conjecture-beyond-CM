import MumfordUpstream.AlgebraicExteriorModuleSheaf

/-! The pullback of regular exterior forms over the fixed complex
base, as a structure-linear map of algebraic module sheaves. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {X Y : Over complexBase} (f : X ⟶ Y) (q : ℕ)

private abbrev P (Z : Over complexBase) := exteriorModulePresheaf Z q
private abbrev F (Z : Over complexBase) := exteriorModuleSheaf Z q
private abbrev D := (Scheme.Modules.pushforward f.left).obj (F q X)
private abbrev J (Z : Over complexBase) :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 Z.left.ringCatSheaf.obj)).unit.app (P q Z)

attribute [local instance] sectionAlgebra

private def exteriorPresheafToPushforward : P q Y ⟶ (D f q).val where
  app U := by
    let R := Y.left.ringCatSheaf.obj.obj U
    let M := (P q Y).obj U
    let N := (D f q).val.obj U
    let s (a : M) : N := (J q X).app (op (f.left ⁻¹ᵁ U.unop))
      (formsMap (CommAlgCat.ofHom (sectionPullback f U.unop)) q a)
    let l : M →ₗ[R] N := {
      toFun := s
      map_add' := fun a b => by dsimp only [s]; rw [map_add, map_add]
      map_smul' := fun a b => by
        dsimp only [s]
        rw [formsMap_smul, map_smul]
        rfl }
    exact ConcreteCategory.ofHom (C := ModuleCat R) (X := M) (Y := N) l
  naturality {U V} r := by
    apply ConcreteCategory.hom_ext
    intro a
    let s := ((Opens.map f.left.base).op.map r)
    let pU := CommAlgCat.ofHom (sectionPullback f U.unop)
    let pV := CommAlgCat.ofHom (sectionPullback f V.unop)
    let rY := (sectionAlgebraFunctor Y).map r
    let rX := (sectionAlgebraFunctor X).map s
    let a₀ : Forms ((sectionAlgebraFunctor Y).obj U) q := a
    let b := formsMap pU q a₀
    have h : rY ≫ pV = pU ≫ rX := by
      apply CommAlgCat.hom_ext
      exact (sectionPullback_naturality f r).symm
    change (J q X).app _ (formsMap pV q (formsMap rY q a₀)) =
      (F q X).val.map s ((J q X).app _ b)
    calc
      _ = (J q X).app _ (formsMap rX q b) := by
        change (J q X).app _ (formsMap pV q (formsMap rY q a₀)) =
          (J q X).app _ (formsMap rX q (formsMap pU q a₀))
        rw [← formsMap_comp, ← formsMap_comp, h]
        rfl
      _ = _ := PresheafOfModules.naturality_apply (J q X) s b

/-- The actual pullback of algebraic exterior forms as a morphism
to the pushforward of the same exterior degree. -/
def exteriorModuleSheafToPushforward : F q Y ⟶ D f q :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 Y.left.ringCatSheaf.obj)).homEquiv _ _).symm
    (exteriorPresheafToPushforward f q)

theorem exteriorModuleSheafToPushforward_native (U : Y.left.Opens)
    (a : (P q Y).obj (op U)) :
    (exteriorModuleSheafToPushforward f q).val.app (op U) ((J q Y).app (op U) a) =
      (J q X).app (op (f.left ⁻¹ᵁ U)) (formsMap (CommAlgCat.ofHom (sectionPullback f U)) q a) := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 Y.left.ringCatSheaf.obj)
  let G := SheafOfModules.forget Y.left.ringCatSheaf ⋙
    PresheafOfModules.restrictScalars (𝟙 Y.left.ringCatSheaf.obj)
  let m := exteriorModuleSheafToPushforward f q
  have hm : adj.unit.app (P q Y) ≫ G.map m = exteriorPresheafToPushforward f q :=
    (adj.homEquiv_unit _ _ m).symm.trans ((adj.homEquiv _ _).apply_symm_apply _)
  exact congrArg (fun g => g.app (op U) a) hm

#print axioms exteriorModuleSheafToPushforward_native

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
