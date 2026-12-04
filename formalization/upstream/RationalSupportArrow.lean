import MumfordUpstream.SupportCoefficientNormalization
import MumfordUpstream.LocalSupportInjective

/-! # The native localization arrow after forgetting rational coefficients -/

namespace MumfordUpstream.RationalSupportArrow

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport Mumford.RationalCoefficientSheaves
open MumfordUpstream.SupportCoefficientNormalization
open MumfordUpstream.LocalSupportInjective
open OAI.AlgebraicTopology.Support.SheafCohomology.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev Ab := AddCommGrpCat.{0}
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab
private abbrev addConst (X : TopCat.{0}) :=
  (constantSheaf (Opens.grothendieckTopology X) Ab).obj (AddCommGrpCat.of ℚ)

local instance rationalHasDerived (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance additiveHasDerived (X : TopCat.{0}) : HasDerivedCategory (ASh X) := HasDerivedCategory.standard _

local instance rationalPushforwardAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) : (rationalSheafPushforward f).Additive where
  map_add := by intros; apply Sheaf.hom_ext; rfl

local instance additivePushforwardAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) : (TopCat.Sheaf.pushforward Ab f).Additive where
  map_add := by intros; rfl

private abbrev K₀ {C : Type*} [Category C] [Abelian C] (A : C) : CochainComplex.Plus C :=
  ⟨(CochainComplex.singleFunctor C 0).obj A, ⟨0, inferInstance⟩⟩

private abbrev singletonTransport {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] {A : C} {B : D} (a : F.obj A ≅ B) :
    F.mapCochainComplexPlus.obj (K₀ A) ≅ K₀ B :=
  (CochainComplex.Plus.fullyFaithfulι D).preimageIso
    ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).app A ≪≫ (CochainComplex.singleFunctor D 0).mapIso a)

private abbrev restrictionModel {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] {A : C} {B : D} (f : B ⟶ F.obj A) :
    K₀ B ⟶ F.mapCochainComplexPlus.obj (K₀ A) := by
  let p : K₀ B ⟶ K₀ (F.obj A) := ⟨(CochainComplex.singleFunctor D 0).map f⟩
  let c : F.mapCochainComplexPlus.obj (K₀ A) ≅ K₀ (F.obj A) :=
    (CochainComplex.Plus.fullyFaithfulι D).preimageIso ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).app A)
  exact p ≫ c.inv

private theorem derivedSingletonTransport_normalized {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {A : C} {B : D} (a : F.obj A ≅ B) :
    F.rightDerivedFunctorPlusUnit.app (K₀ A) ≫ (rightDerivedSingleTransport F a 0).hom =
      (DerivedCategory.Plus.Q (C := D)).map (singletonTransport F a).hom := by
  let u := F.rightDerivedFunctorPlusUnit.app (K₀ A)
  let : IsIso u := isIso_rightDerivedUnit_of_exact F (K₀ A)
  change u ≫ inv u ≫ (DerivedCategory.Plus.Q (C := D)).map (singletonTransport F a).hom = _
  exact IsIso.hom_inv_id_assoc _ _

/-- The additive derived restriction with its constant sheaf explicitly in degree zero. -/
def additiveRestrictionSingle {U X : TopCat.{0}} (j : U ⟶ X) :
    (DerivedCategory.Plus.singleFunctor (ASh X) 0).obj (addConst X) ⟶
      (TopCat.Sheaf.pushforward Ab j).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor (ASh U) 0).obj (addConst U)) :=
  (DerivedCategory.Plus.Q (C := ASh X)).map
      (restrictionModel (TopCat.Sheaf.pushforward Ab j) (constantRestriction j (AddCommGrpCat.of ℚ))) ≫
    (TopCat.Sheaf.pushforward Ab j).rightDerivedFunctorPlusUnit.app (K₀ (addConst U))

private theorem coefficientRestrictionOnComplex {U X : TopCat.{0}} (j : U ⟶ X) :
    let P := rationalSheafPushforward j
    let W := TopCat.Sheaf.pushforward Ab j
    let F := rationalSheafForget X
    let G := rationalSheafForget U
    F.mapCochainComplexPlus.map (restrictionModel P (constantSheafRestriction j)) ≫
        W.mapCochainComplexPlus.map (singletonTransport G (rationalSheafForgetConstantIso U)).hom =
      (singletonTransport F (rationalSheafForgetConstantIso X)).hom ≫
        restrictionModel W (constantRestriction j (AddCommGrpCat.of ℚ)) := by
  dsimp only
  let F := rationalSheafForget X
  let G := rationalSheafForget U
  let P := rationalSheafPushforward j
  let W := TopCat.Sheaf.pushforward Ab j
  let q := constantSheafRestriction j
  let a := constantRestriction j (AddCommGrpCat.of ℚ)
  let e := (rationalSheafForgetConstantIso U).hom
  let f := (rationalSheafForgetConstantIso X).hom
  have h₀ : F.map q ≫ W.map e = f ≫ a := by
    have h := rationalConstantRestriction_forget j
    change F.map q ≫ 𝟙 _ ≫ W.map e = f ≫ a at h
    rwa [Category.id_comp] at h
  apply (CochainComplex.Plus.ι (ASh X)).map_injective
  apply HomologicalComplex.Hom.ext
  funext n
  let cP := (singleMapHomologicalComplex P (.up ℤ) 0).app (constantRationalSheaf U)
  let cG := (singleMapHomologicalComplex G (.up ℤ) 0).app (constantRationalSheaf U)
  let cF := (singleMapHomologicalComplex F (.up ℤ) 0).app (constantRationalSheaf X)
  let cW := (singleMapHomologicalComplex W (.up ℤ) 0).app (addConst U)
  change (((F.mapHomologicalComplex (.up ℤ)).map ((CochainComplex.singleFunctor _ 0).map q ≫ cP.inv)) ≫
      ((W.mapHomologicalComplex (.up ℤ)).map (cG.hom ≫ (CochainComplex.singleFunctor _ 0).map e))).f n =
    ((cF.hom ≫ (CochainComplex.singleFunctor _ 0).map f) ≫ ((CochainComplex.singleFunctor _ 0).map a ≫ cW.inv)).f n
  by_cases hn : n = 0
  · subst n
    simp only [Functor.map_comp, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, cP, cG, cF, cW,
      Iso.app_hom, Iso.app_inv,
      singleMapHomologicalComplex_inv_app_self, singleMapHomologicalComplex_hom_app_self,
      CochainComplex.singleFunctor, HomologicalComplex.single_map_f_self, Functor.map_comp, Category.assoc,
      Iso.map_inv_hom_id_assoc, Iso.inv_hom_id_assoc]
    let E := singleObjXSelf (.up ℤ) 0 (constantRationalSheaf U)
    have hE : F.map (P.map E.inv) ≫ W.map (G.map E.hom) = 𝟙 _ := E.map_inv_hom_id (P ⋙ F)
    rw [reassoc_of% hE]
    let B₀ := singleObjXSelf (.up ℤ) 0 (constantRationalSheaf X)
    let B₁ := singleObjXSelf (.up ℤ) 0 (P.obj (constantRationalSheaf U))
    let B₂ := singleObjXSelf (.up ℤ) 0 (W.obj (addConst U))
    let B₃ := singleObjXSelf (.up ℤ) 0 (addConst U)
    change F.map B₀.hom ≫ F.map q ≫ F.map B₁.inv ≫ F.map B₁.hom ≫ W.map e ≫ W.map B₃.inv =
      F.map B₀.hom ≫ f ≫ a ≫ B₂.inv ≫ B₂.hom ≫ W.map B₃.inv
    simp only [Iso.map_inv_hom_id_assoc, Iso.inv_hom_id_assoc, reassoc_of% h₀]
  · apply (W.map_isZero (isZero_single_obj_X (.up ℤ) 0 (addConst U) n hn)).eq_of_tgt

set_option maxHeartbeats 1000000 in
/-- The actual rational localization arrow commutes with forgetting coefficients,
with its source and target identified by the canonical derived unit maps. -/
def rationalSupportForgetArrowIso {U X : TopCat.{0}} (j : U ⟶ X) :
    Arrow.mk ((rationalSheafForget X).rightDerivedFunctorPlus.map (derivedConstantRestriction j)) ≅
      Arrow.mk (additiveRestrictionSingle j) := by
  let F := rationalSheafForget X
  let G := rationalSheafForget U
  let P := rationalSheafPushforward j
  let W := TopCat.Sheaf.pushforward Ab j
  let x := K₀ (constantRationalSheaf X)
  let y := K₀ (constantRationalSheaf U)
  let z := K₀ (addConst U)
  let A := (DerivedCategory.Plus.Q (C := RationalSheaves X))
  let B := (DerivedCategory.Plus.Q (C := ASh X))
  let C := (DerivedCategory.Plus.Q (C := ASh U))
  let q := restrictionModel P (constantSheafRestriction j)
  let a := restrictionModel W (constantRestriction j (AddCommGrpCat.of ℚ))
  let e := singletonTransport G (rationalSheafForgetConstantIso U)
  let f := singletonTransport F (rationalSheafForgetConstantIso X)
  let g := rightDerivedSingleTransport G (rationalSheafForgetConstantIso U) 0
  let h := rightDerivedSingleTransport F (rationalSheafForgetConstantIso X) 0
  let u := F.rightDerivedFunctorPlusUnit.app x
  let : IsIso u := isIso_rightDerivedUnit_of_exact F x
  let t := (rationalSheafForgetDerivedPushforwardIso j).app (constantRationalComplex U)
  refine Arrow.isoMk h (t ≪≫ W.rightDerivedFunctorPlus.mapIso g) ?_
  symm
  change F.rightDerivedFunctorPlus.map (derivedConstantRestriction j) ≫ (t ≪≫ W.rightDerivedFunctorPlus.mapIso g).hom =
    h.hom ≫ additiveRestrictionSingle j
  apply (cancel_epi u).1
  have hF : B.map (F.mapCochainComplexPlus.map q) ≫ F.rightDerivedFunctorPlusUnit.app (P.mapCochainComplexPlus.obj y) =
      u ≫ F.rightDerivedFunctorPlus.map (A.map q) := F.rightDerivedFunctorPlusUnit.naturality q
  have hG : G.rightDerivedFunctorPlusUnit.app y ≫ g.hom = C.map e.hom :=
    derivedSingletonTransport_normalized G (rationalSheafForgetConstantIso U)
  have hX : u ≫ h.hom = B.map f.hom := derivedSingletonTransport_normalized F (rationalSheafForgetConstantIso X)
  have hW : B.map (W.mapCochainComplexPlus.map e.hom) ≫ W.rightDerivedFunctorPlusUnit.app z =
      W.rightDerivedFunctorPlusUnit.app (G.mapCochainComplexPlus.obj y) ≫ W.rightDerivedFunctorPlus.map (C.map e.hom) :=
    W.rightDerivedFunctorPlusUnit.naturality e.hom
  have hT : F.rightDerivedFunctorPlusUnit.app (P.mapCochainComplexPlus.obj y) ≫
      F.rightDerivedFunctorPlus.map (P.rightDerivedFunctorPlusUnit.app y) ≫ t.hom =
      W.rightDerivedFunctorPlusUnit.app (G.mapCochainComplexPlus.obj y) ≫
        W.rightDerivedFunctorPlus.map (G.rightDerivedFunctorPlusUnit.app y) :=
    rationalSheafForgetDerivedPushforwardIso_unit j y
  let p := F.rightDerivedFunctorPlus.map (P.rightDerivedFunctorPlusUnit.app y)
  let w := W.rightDerivedFunctorPlus.map g.hom
  have hδ : derivedConstantRestriction j = A.map q ≫ P.rightDerivedFunctorPlusUnit.app y := by
    let s : x ⟶ K₀ (P.obj (constantRationalSheaf U)) := ⟨(CochainComplex.singleFunctor _ 0).map (constantSheafRestriction j)⟩
    let c : P.mapCochainComplexPlus.obj y ≅ K₀ (P.obj (constantRationalSheaf U)) :=
      (CochainComplex.Plus.fullyFaithfulι _).preimageIso
        ((HomologicalComplex.singleMapHomologicalComplex P (.up ℤ) 0).app (constantRationalSheaf U))
    change A.map s ≫ A.map c.inv ≫ P.rightDerivedFunctorPlusUnit.app y = A.map (s ≫ c.inv) ≫ _
    rw [Functor.map_comp, Category.assoc]
  rw [hδ]
  change u ≫ F.rightDerivedFunctorPlus.map (A.map q ≫ P.rightDerivedFunctorPlusUnit.app y) ≫ (t.hom ≫ w) =
    u ≫ h.hom ≫ B.map a ≫ W.rightDerivedFunctorPlusUnit.app z
  rw [Functor.map_comp, Category.assoc, ← Category.assoc u, ← hF]
  rw [← Category.assoc u, hX]
  simp only [Category.assoc]
  rw [reassoc_of% hT]
  rw [← Functor.map_comp, hG, ← hW, ← Functor.map_comp_assoc, coefficientRestrictionOnComplex]
  exact Functor.map_comp_assoc B f.hom a _

#print axioms rationalSupportForgetArrowIso

private abbrev eNat := ComplexShape.embeddingUpNat

private abbrev extensionSingleton (X : TopCat.{0}) : CochainComplex.Plus (ASh X) :=
  ⟨((CochainComplex.single₀ _).obj (addConst X)).extend eNat, ⟨0, inferInstance⟩⟩

private def extensionSingletonIso (X : TopCat.{0}) : extensionSingleton X ≅ K₀ (addConst X) :=
  (CochainComplex.Plus.fullyFaithfulι (ASh X)).preimageIso (extendSingleIso eNat (addConst X) 0 0 rfl)

private abbrev extendedRestrictionModel (X : TopCat.{0}) (U : Opens X) : extensionSingleton X ⟶
    (TopCat.Sheaf.pushforward Ab U.inclusion').mapCochainComplexPlus.obj (extensionSingleton (TopCat.of U)) :=
  let W := TopCat.Sheaf.pushforward Ab U.inclusion'
  let c := constantRestriction U.inclusion' (AddCommGrpCat.of ℚ)
  let r := (CochainComplex.single₀ _).map c ≫ (singleMapHomologicalComplex W (.up ℕ) 0).inv.app _
  let e := @OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso
      _ _ _ _ _ _ _ _ W (additivePushforwardAdditive U.inclusion') _ _ _ _
      ((CochainComplex.single₀ _).obj (addConst (TopCat.of U))) eNat
  ⟨extendMap r eNat ≫ e.inv⟩

private theorem additiveExtensionRestrictionOnComplex (X : TopCat.{0}) (U : Opens X) :
    let W := TopCat.Sheaf.pushforward Ab U.inclusion'
    extendedRestrictionModel X U ≫ W.mapCochainComplexPlus.map (extensionSingletonIso (TopCat.of U)).hom =
      (extensionSingletonIso X).hom ≫ restrictionModel W (constantRestriction U.inclusion' (AddCommGrpCat.of ℚ)) := by
  dsimp only
  let Y := TopCat.of U
  let W := TopCat.Sheaf.pushforward Ab U.inclusion'
  let c := constantRestriction U.inclusion' (AddCommGrpCat.of ℚ)
  let L := (CochainComplex.single₀ _).obj (addConst Y)
  let e := @OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso
      _ _ _ _ _ _ _ _ W (additivePushforwardAdditive U.inclusion') _ _ _ _ L eNat
  let nW := (singleMapHomologicalComplex W (.up ℕ) 0).app (addConst Y)
  let zW := (singleMapHomologicalComplex W (.up ℤ) 0).app (addConst Y)
  let eX := extendSingleIso eNat (addConst X) 0 0 rfl
  let eY := extendSingleIso eNat (addConst Y) 0 0 rfl
  let r := (CochainComplex.single₀ _).map c ≫ nW.inv
  apply (CochainComplex.Plus.ι (ASh X)).map_injective
  apply HomologicalComplex.Hom.ext
  funext k
  change ((extendMap r eNat ≫ e.inv) ≫ (W.mapHomologicalComplex (.up ℤ)).map eY.hom).f k =
    (eX.hom ≫ ((CochainComplex.singleFunctor _ 0).map c ≫ zW.inv)).f k
  by_cases hk : k = 0
  · subst k
    let eL := L.extendXIso eNat (show eNat.f (0 : ℕ) = (0 : ℤ) from rfl)
    let eM := ((W.mapHomologicalComplex (.up ℕ)).obj L).extendXIso eNat (show eNat.f (0 : ℕ) = (0 : ℤ) from rfl)
    have he : e.hom.f 0 = W.map eL.hom ≫ eM.inv :=
      OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso_hom_f _ _ _ (i := 0) rfl
    have hi : e.inv.f 0 = eM.hom ≫ W.map eL.inv := by
      have hm : IsIso (e.hom.f 0) := inferInstance
      apply (cancel_mono (e.hom.f 0)).1
      rw [← HomologicalComplex.comp_f, e.inv_hom_id, HomologicalComplex.id_f]
      rw [he]
      simp only [Category.assoc, ← W.map_comp_assoc, Iso.inv_hom_id, W.map_id, Category.id_comp, Iso.hom_inv_id]
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
    rw [extendMap_f r eNat (i := 0) (i' := 0) rfl, hi]
    simp only [extendSingleIso_hom_f, r, HomologicalComplex.comp_f, nW, zW, eX, eY,
      Iso.app_inv, singleMapHomologicalComplex_inv_app_self, CochainComplex.singleFunctor, CochainComplex.single₀,
      HomologicalComplex.single_map_f_self, Functor.map_comp, Category.assoc]
    let Lₓ := (CochainComplex.single₀ _).obj (addConst X)
    let eₓ := Lₓ.extendXIso eNat (show eNat.f (0 : ℕ) = (0 : ℤ) from rfl)
    let Nₓ := singleObjXSelf (.up ℕ) 0 (addConst X)
    let Nᵧ := singleObjXSelf (.up ℕ) 0 (addConst Y)
    let N₀ := singleObjXSelf (.up ℕ) 0 (W.obj (addConst Y))
    let Zᵧ := singleObjXSelf (.up ℤ) 0 (addConst Y)
    let Z₀ := singleObjXSelf (.up ℤ) 0 (W.obj (addConst Y))
    change eₓ.hom ≫ Nₓ.hom ≫ c ≫ N₀.inv ≫ N₀.hom ≫ W.map Nᵧ.inv ≫ eM.inv ≫ eM.hom ≫
        W.map eL.inv ≫ W.map eL.hom ≫ W.map Nᵧ.hom ≫ W.map Zᵧ.inv =
      eₓ.hom ≫ Nₓ.hom ≫ c ≫ Z₀.inv ≫ Z₀.hom ≫ W.map Zᵧ.inv
    simp only [Iso.inv_hom_id_assoc, Iso.map_inv_hom_id_assoc]
  · apply (W.map_isZero (isZero_single_obj_X (.up ℤ) 0 (addConst Y) k hk)).eq_of_tgt

set_option maxHeartbeats 1000000 in
/-- The single-degree additive arrow and the extended-complex additive arrow
agree by the canonical extension comparison. -/
def additiveExtendedRestrictionArrowIso (X : TopCat.{0}) (U : Opens X) :
    Arrow.mk (additiveDerivedConstantRestriction X U) ≅ Arrow.mk (additiveRestrictionSingle U.inclusion') := by
  let W := TopCat.Sheaf.pushforward Ab U.inclusion'
  let Y := TopCat.of U
  let p := DerivedCategory.Plus.Q (C := ASh Y)
  let q := DerivedCategory.Plus.Q (C := ASh X)
  let a := extensionSingletonIso X
  let b := extensionSingletonIso Y
  let g := extendedRestrictionModel X U
  let h := restrictionModel W (constantRestriction U.inclusion' (AddCommGrpCat.of ℚ))
  let u := W.rightDerivedFunctorPlusUnit
  refine Arrow.isoMk (additiveConstantInDerivedSingleIso X)
    (W.rightDerivedFunctorPlus.mapIso (additiveConstantInDerivedSingleIso Y)) ?_
  symm
  change (q.map g ≫ u.app (extensionSingleton Y)) ≫ W.rightDerivedFunctorPlus.map (p.map b.hom) =
    q.map a.hom ≫ (q.map h ≫ u.app (K₀ (addConst Y)))
  have hn : q.map (W.mapCochainComplexPlus.map b.hom) ≫ u.app (K₀ (addConst Y)) =
    u.app (extensionSingleton Y) ≫ W.rightDerivedFunctorPlus.map (p.map b.hom) := u.naturality b.hom
  rw [Category.assoc, ← hn, ← Functor.map_comp_assoc, additiveExtensionRestrictionOnComplex, Functor.map_comp_assoc]

#print axioms additiveExtendedRestrictionArrowIso

end

end MumfordUpstream.RationalSupportArrow
