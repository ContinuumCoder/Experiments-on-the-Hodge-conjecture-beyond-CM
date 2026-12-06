import MumfordUpstream.ModuleSheafificationOpenRestriction
import OAI.AlgebraicGeometry.SheafCohomology.Projective.TensorFrameSections

/-! An open restriction detects the isomorphism of a sheafified map
and its tensor with an arbitrary module sheaf. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {X Y : Scheme.{0}} (f : Y ⟶ X) [IsOpenImmersion f]

private abbrev sh (Z : Scheme.{0}) := PresheafOfModules.sheafification (𝟙 Z.ringCatSheaf.obj)
private abbrev Adj (Z : Scheme.{0}) := PresheafOfModules.sheafificationAdjunction (𝟙 Z.ringCatSheaf.obj)
private abbrev R := openPresheafModulesRestrict f
private abbrev S := Scheme.Modules.restrictFunctor f

theorem restrictModuleSheafificationIso_naturality {P Q : X.PresheafOfModules} (g : P ⟶ Q) :
    (sh Y).map ((R f).map g) ≫ (restrictModuleSheafificationIso f Q).hom =
      (restrictModuleSheafificationIso f P).hom ≫ (S f).map ((sh X).map g) := by
  let eP := restrictModuleSheafificationIso f P
  let eQ := restrictModuleSheafificationIso f Q
  let A := Adj Y
  apply (A.homEquiv _ _).injective
  rw [A.homEquiv_unit, A.homEquiv_unit]
  change A.unit.app ((R f).obj P) ≫ (((sh Y).map ((R f).map g)).val ≫ eQ.hom.val) =
    A.unit.app ((R f).obj P) ≫ (eP.hom.val ≫ ((S f).map ((sh X).map g)).val)
  have hn : (R f).map g ≫ A.unit.app ((R f).obj Q) =
      A.unit.app ((R f).obj P) ≫ ((sh Y).map ((R f).map g)).val :=
    A.unit.naturality ((R f).map g)
  rw [← Category.assoc, ← hn, Category.assoc, ← Category.assoc (A.unit.app _),
    restrictModuleSheafificationIso_unit, restrictModuleSheafificationIso_unit]
  have h : g ≫ (Adj X).unit.app Q = (Adj X).unit.app P ≫ ((sh X).map g).val :=
    (Adj X).unit.naturality g
  change (R f).map g ≫ (R f).map ((Adj X).unit.app Q) =
    (R f).map ((Adj X).unit.app P) ≫ (R f).map ((sh X).map g).val
  rw [← (R f).map_comp, ← (R f).map_comp]
  exact congrArg ((R f).map) h

/-- An isomorphism of the restricted presheaf induces an isomorphism
of the actual restricted sheafification map. -/
theorem map_sheafification_isIso_of_openMap {P Q : X.PresheafOfModules} (g : P ⟶ Q)
    [IsIso ((R f).map g)] : IsIso ((S f).map ((sh X).map g)) := by
  let a := restrictModuleSheafificationIso f P
  let b := restrictModuleSheafificationIso f Q
  have h : (S f).map ((sh X).map g) = a.inv ≫ (sh Y).map ((R f).map g) ≫ b.hom := by
    calc
      _ = a.inv ≫ a.hom ≫ (S f).map ((sh X).map g) := by rw [a.inv_hom_id_assoc]
      _ = _ := congrArg (a.inv ≫ ·) (restrictModuleSheafificationIso_naturality f g).symm
  rw [h]
  infer_instance

local instance restrictionMapSchemeMonoidal (Z : Scheme.{0}) : MonoidalCategory Z.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory Z

local instance restrictionMapSheafMonoidal (Z : Scheme.{0}) : MonoidalCategory (SheafOfModules Z.ringCatSheaf) := by
  change MonoidalCategory Z.Modules
  exact restrictionMapSchemeMonoidal Z

/-- Tensoring a map of module sheaves with a fixed sheaf preserves
its property of becoming an isomorphism on an open immersion. -/
theorem map_whiskerRight_isIso_of_openMap {P Q : X.Modules} (g : P ⟶ Q) (N : X.Modules)
    [IsIso ((S f).map g)] : IsIso ((S f).map (g ▷ N)) := by
  let a := TensorSections.monoidalTensorObjIso P N
  let b := TensorSections.monoidalTensorObjIso Q N
  let r := g.val ⊗ₘ 𝟙 N.val
  have (U : Y.Opensᵒᵖ) : IsIso (((R f).map r).app U) := by
    let V := op (f ''ᵁ U.unop)
    have h : Function.Bijective (g.val.app V) := by
      exact ConcreteCategory.bijective_of_isIso
        ((SheafOfModules.evaluation Y.ringCatSheaf U).map ((S f).map g))
    let : IsIso (g.val.app V) := (ConcreteCategory.isIso_iff_bijective _).mpr h
    let A : CommRingCat := X.presheaf.obj V
    let : MonoidalCategory (ModuleCat A) := ModuleCat.monoidalCategory
    let gV : ModuleCat.of A (P.val.obj V) ⟶ ModuleCat.of A (Q.val.obj V) := g.val.app V
    let : IsIso gV := inferInstanceAs (IsIso (g.val.app V))
    let e := (asIso gV ⊗ᵢ (Iso.refl (ModuleCat.of A (N.val.obj V))))
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact ConcreteCategory.bijective_of_isIso e.hom
  let e := PresheafOfModules.isoMk (fun U => asIso (((R f).map r).app U)) (by
    intro U V i
    exact ((R f).map r).naturality i)
  let : IsIso ((R f).map r) := e.isIso_hom
  let : IsIso ((S f).map ((sh X).map r)) := map_sheafification_isIso_of_openMap f r
  have h : g ▷ N = a.hom ≫ (sh X).map r ≫ b.inv := by
    have he := TensorFrameSections.monoidalTensorObjIso_inv_natural g (𝟙 N)
    simp only [tensorHom_id] at he
    change (sh X).map r ≫ b.inv = a.inv ≫ (g ▷ N) at he
    rw [he, Iso.hom_inv_id_assoc]
  rw [h, Functor.map_comp, Functor.map_comp]
  infer_instance

#print axioms map_sheafification_isIso_of_openMap
#print axioms map_whiskerRight_isIso_of_openMap

end
end MumfordUpstream
