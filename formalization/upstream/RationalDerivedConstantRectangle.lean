import MumfordUpstream.RationalConstantRectangle

/-! # Derived restriction of constants commutes with geometric homeomorphisms -/

namespace MumfordUpstream.RationalDerivedConstantRectangle

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open MumfordUpstream.RationalConstantRectangle

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

local instance rationalHasDerived (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) :=
  HasDerivedCategory.standard _
local instance rationalPushforwardAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (rationalSheafPushforward f).Additive where
  map_add := by intros; apply Sheaf.hom_ext; rfl
local instance rationalPushforwardEquivalence {X Y : TopCat.{0}} (e : X ≅ Y) :
    (rationalSheafPushforward e.hom).IsEquivalence := (rationalSheafPushforwardEquivalence e).isEquivalence_functor
local instance rationalPushforwardInjectives {X Y : TopCat.{0}} (e : X ≅ Y) :
    (rationalSheafPushforward e.hom).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_isEquivalence

private abbrev single₀ {A : Type*} [Category A] [Abelian A] (a : A) : CochainComplex.Plus A :=
  ⟨(CochainComplex.singleFunctor A 0).obj a, ⟨0, inferInstance⟩⟩

private abbrev singleMapIso {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.Additive] (a : A) :
    F.mapCochainComplexPlus.obj (single₀ a) ≅ single₀ (F.obj a) :=
  (CochainComplex.Plus.fullyFaithfulι B).preimageIso ((singleMapHomologicalComplex F (.up ℤ) 0).app a)

private abbrev C₀ (X : TopCat.{0}) := single₀ (constantRationalSheaf X)
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := RationalSheaves X)

private def constantRestrictionCochain {X Y : TopCat.{0}} (f : X ⟶ Y) :
    C₀ Y ⟶ (rationalSheafPushforward f).mapCochainComplexPlus.obj (C₀ X) :=
  ⟨(CochainComplex.singleFunctor _ 0).map (constantSheafRestriction f)⟩ ≫
    (singleMapIso (rationalSheafPushforward f) (constantRationalSheaf X)).inv

private theorem constantRestrictionCochain_f_zero {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (constantRestrictionCochain f).hom.f 0 =
      (singleObjXSelf (.up ℤ) 0 (constantRationalSheaf Y)).hom ≫
      constantSheafRestriction f ≫ (rationalSheafPushforward f).map
        (singleObjXSelf (.up ℤ) 0 (constantRationalSheaf X)).inv := by
  let F := rationalSheafPushforward f
  let a := constantRationalSheaf X
  let b := constantRationalSheaf Y
  change ((CochainComplex.singleFunctor _ 0).map (constantSheafRestriction f) ≫
    ((singleMapHomologicalComplex F (.up ℤ) 0).app a).inv).f 0 = _
  simp only [HomologicalComplex.comp_f, Iso.app_inv, singleMapHomologicalComplex_inv_app_self,
    CochainComplex.singleFunctor, HomologicalComplex.single_map_f_self, Category.assoc, F, a, Iso.inv_hom_id_assoc]

variable {U X : TopCat.{0}} (j : U ⟶ X) (u : U ≅ U) (e : X ≅ X)
  (comm : j ≫ e.hom = u.hom ≫ j)

private abbrev J := rationalSheafPushforward j
private abbrev S := rationalSheafPushforward u.hom
private abbrev P := rationalSheafPushforward e.hom
private abbrev η := rationalPushforwardRectangleIso j j u.hom e.hom comm
private abbrev α := mapCochainComplexPlusCompNatIso (J j) (P e) (η j u e comm)
private abbrev square := derivedRationalPushforwardSquareIso j j u e comm

private theorem cochainSquare :
    constantRestrictionCochain e.hom ≫ (P e).mapCochainComplexPlus.map (constantRestrictionCochain j) ≫
      (α j u e comm).hom.app (C₀ U) =
      constantRestrictionCochain j ≫ (J j).mapCochainComplexPlus.map (constantRestrictionCochain u.hom) := by
  apply (CochainComplex.Plus.ι (RationalSheaves X)).map_injective
  apply HomologicalComplex.Hom.ext
  funext n
  by_cases hn : n = 0
  · subst n
    change (constantRestrictionCochain e.hom).hom.f 0 ≫
      (P e).map ((constantRestrictionCochain j).hom.f 0) ≫
      ((α j u e comm).hom.app (C₀ U)).hom.f 0 =
      (constantRestrictionCochain j).hom.f 0 ≫ (J j).map ((constantRestrictionCochain u.hom).hom.f 0)
    simp only [constantRestrictionCochain_f_zero, mapCochainComplexPlusCompNatIso_hom_f,
      Functor.map_comp, Category.assoc, Iso.map_inv_hom_id_assoc]
    let a := (singleObjXSelf (.up ℤ) 0 (constantRationalSheaf X)).hom
    let b := (singleObjXSelf (.up ℤ) 0 (constantRationalSheaf U)).inv
    let c := (η j u e comm).hom
    have h₁ : (P e).map ((J j).map b) ≫ c.app ((C₀ U).obj.X 0) =
        c.app (constantRationalSheaf U) ≫ (J j).map ((S u).map b) := c.naturality b
    have h₂ := rationalConstantRestriction_rectangle j j u.hom e.hom comm
    rw [h₁]
    simpa only [Category.assoc] using congrArg (fun z => a ≫ z ≫ (J j).map ((S u).map b)) h₂
  · apply ((S u ⋙ J j).map_isZero (isZero_single_obj_X (.up ℤ) 0
      (constantRationalSheaf U) n hn)).eq_of_tgt

private theorem restriction_normalized (j : U ⟶ X) :
    derivedConstantRestriction j = (Q X).map (constantRestrictionCochain j) ≫
      (J j).rightDerivedFunctorPlusUnit.app (C₀ U) := by
  let a : C₀ X ⟶ single₀ ((J j).obj (constantRationalSheaf U)) :=
    ⟨(CochainComplex.singleFunctor _ 0).map (constantSheafRestriction j)⟩
  let b := (singleMapIso (J j) (constantRationalSheaf U)).inv
  exact (Functor.map_comp_assoc (Q X) a b ((J j).rightDerivedFunctorPlusUnit.app (C₀ U))).symm

/-- The genuine derived augmentation by the ambient constants commutes
with the topological deck comparisons on the actual pair. -/
theorem derivedConstantRestriction_rectangle :
    (derivedRationalPushforwardConstantIso e).inv ≫
      (derivedRationalPushforward e.hom).map (derivedConstantRestriction j) ≫
      (square j u e comm).hom.app (constantRationalComplex U) =
    derivedConstantRestriction j ≫ (derivedRationalPushforward j).map (derivedRationalPushforwardConstantIso u).inv := by
  let p := constantRestrictionCochain e.hom
  let q := constantRestrictionCochain j
  let r := constantRestrictionCochain u.hom
  let i := (P e).rightDerivedFunctorPlusUnit.app (C₀ X)
  let k := (P e).rightDerivedFunctorPlusUnit.app ((J j).mapCochainComplexPlus.obj (C₀ U))
  let v := (J j).rightDerivedFunctorPlusUnit.app (C₀ U)
  let w := (J j).rightDerivedFunctorPlusUnit.app ((S u).mapCochainComplexPlus.obj (C₀ U))
  let z := (S u).rightDerivedFunctorPlusUnit.app (C₀ U)
  let d := (square j u e comm).hom.app ((Q U).obj (C₀ U))
  let a := (α j u e comm).hom.app (C₀ U)
  let qE := (P e).mapCochainComplexPlus.map q
  let rJ := (J j).mapCochainComplexPlus.map r
  let RE := derivedRationalPushforward e.hom
  let RJ := derivedRationalPushforward j
  have hs : k ≫ RE.map v ≫ d = (Q X).map a ≫ w ≫ RJ.map z :=
    derivedRectangleNormalization (S u) (P e) (J j) (η j u e comm) (C₀ U)
  have hn : (Q X).map qE ≫ k = i ≫ RE.map ((Q X).map q) := (P e).rightDerivedFunctorPlusUnit.naturality q
  have hm : (Q X).map rJ ≫ w = v ≫ RJ.map ((Q U).map r) := (J j).rightDerivedFunctorPlusUnit.naturality r
  rw [restriction_normalized]
  change ((Q X).map p ≫ i) ≫ RE.map ((Q X).map q ≫ v) ≫ d =
    ((Q X).map q ≫ v) ≫ RJ.map ((Q U).map r ≫ z)
  calc
    _ = (Q X).map p ≫ (i ≫ RE.map ((Q X).map q)) ≫ RE.map v ≫ d := by
      rw [RE.map_comp]; simp only [Category.assoc]
    _ = (Q X).map (p ≫ qE) ≫ (k ≫ RE.map v ≫ d) := by
      rw [← hn, (Q X).map_comp]; simp only [Category.assoc]
    _ = (Q X).map (p ≫ qE ≫ a) ≫ w ≫ RJ.map z := by
      rw [hs]
      simp only [(Q X).map_comp, Category.assoc]
    _ = (Q X).map (q ≫ rJ) ≫ w ≫ RJ.map z := by rw [cochainSquare j u e comm]
    _ = (Q X).map q ≫ (v ≫ RJ.map ((Q U).map r)) ≫ RJ.map z := by
      rw [(Q X).map_comp]; simp only [Category.assoc, ← hm]
    _ = _ := by rw [RJ.map_comp]; simp only [Category.assoc]

#print axioms derivedConstantRestriction_rectangle

end

end MumfordUpstream.RationalDerivedConstantRectangle
