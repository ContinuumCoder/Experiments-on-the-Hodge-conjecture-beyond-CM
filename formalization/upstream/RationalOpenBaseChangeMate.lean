import MumfordUpstream.RationalDirectImageOpenBaseChange
import MumfordUpstream.RationalOpenGlobalRectangle
import MumfordUpstream.DerivedRestrictionAdjunction
import OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget

/-! # The mate of the right-derived direct-image comparison for an open rectangle -/

namespace MumfordUpstream.RationalOpenBaseChangeMate

open CategoryTheory Limits Functor Opposite TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport Mumford.CurveDerivedPushforward
open MumfordUpstream.RationalDirectImageOpenBaseChange MumfordUpstream.RationalConstantRectangle
open MumfordUpstream.RationalOpenGlobalRectangle MumfordUpstream.DerivedRestrictionAdjunction
open OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000

private abbrev Coeff := ModuleCat.{0} ℚ

local instance (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Coeff := HasDerivedCategory.standard _

local instance {X S : TopCat.{0}} (p : X ⟶ S) : (rationalSheafPushforward p).Additive where
  map_add := by intros; rfl

local instance {X : TopCat.{0}} (U : Opens X) : (openRestriction U).Additive where
  map_add := by intros; rfl

local instance {X : TopCat.{0}} (U : Opens X) : PreservesFiniteLimits (openRestriction U) := by
  let R := openRestriction U
  let F := sheafToPresheaf (Opens.grothendieckTopology ((Opens.toTopCat X).obj U)) Coeff
  let G := sheafToPresheaf (Opens.grothendieckTopology X) Coeff
  let E := (Functor.whiskeringLeft _ _ Coeff).obj U.isOpenEmbedding.functor.op
  have : PreservesFiniteLimits (R ⋙ F) := by
    change PreservesFiniteLimits (G ⋙ E)
    exact comp_preservesFiniteLimits G E
  constructor
  intro J _ _
  let hF : ReflectsLimitsOfShape J F := inferInstance
  exact @preservesLimitsOfShape_of_reflects_of_preserves _ _ _ _ _ _ _ _ R F inferInstance hF

local instance {X : TopCat.{0}} (U : Opens X) : PreservesFiniteColimits (openRestriction U) :=
  preservesFiniteColimits_of_natIso (U.isOpenEmbedding.sheafPullbackIso Coeff)

local instance (X : TopCat.{0}) : (rationalGlobalSections X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Coeff).isRightAdjoint
local instance (X : TopCat.{0}) : (rationalGlobalSections X).Additive := Functor.additive_of_preserves_binary_products _

private abbrev P := @rationalSheafPushforward
private abbrev R := @derivedRationalPushforward
private abbrev D (X : TopCat.{0}) := DerivedCategory.Plus (RationalSheaves X)
private abbrev C (X : TopCat.{0}) := CochainComplex.Plus (RationalSheaves X)
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := RationalSheaves X)
private abbrev β {X S : TopCat.{0}} (p : X ⟶ S) := (P p).rightDerivedFunctorPlusUnit
private abbrev pc {X S : TopCat.{0}} (p : X ⟶ S) := (P p).mapCochainComplexPlus
private abbrev opTop {X : TopCat.{0}} (U : Opens X) := (Opens.toTopCat X).obj U
private abbrev A {X : TopCat.{0}} (U : Opens X) := openRestriction U
private abbrev Ac {X : TopCat.{0}} (U : Opens X) := (A U).mapCochainComplexPlus
private abbrev AR {X : TopCat.{0}} (U : Opens X) := (A U).rightDerivedFunctorPlus
private abbrev a {X : TopCat.{0}} (U : Opens X) := openRestrictionAdjunction U
private abbrev aR {X : TopCat.{0}} (U : Opens X) := exactLeftDerivedAdjunction (A U) (P U.inclusion') (a U)

private def openUnitCochain {X : TopCat.{0}} (U : Opens X) (K : C X) :
    K ⟶ (pc U.inclusion').obj ((Ac U).obj K) := by
  refine ⟨⟨fun n => (a U).unit.app (K.obj.X n), ?_⟩⟩
  intro n m _
  exact ((a U).unit.naturality (K.obj.d n m)).symm

private theorem openDerivedUnit_normalized {X : TopCat.{0}} (U : Opens X) (K : C X) :
    (aR U).unit.app ((Q X).obj K) = (Q X).map (openUnitCochain U K) ≫
      (β U.inclusion').app ((Ac U).obj K) ≫ (R U.inclusion').map ((A U).rightDerivedFunctorPlusUnit.app K) := by
  let u := (A U).rightDerivedFunctorPlusUnit.app K
  let : IsIso u := isIso_rightDerivedUnit_of_exact (A U) K
  let d := R U.inclusion'
  have h := exactLeftDerivedAdjunction_unit (A U) (P U.inclusion') (a U) K
  change (aR U).unit.app ((Q X).obj K) ≫ d.map (inv u) =
    (Q X).map (openUnitCochain U K) ≫ (β U.inclusion').app ((Ac U).obj K) at h
  let b := (Q X).map (openUnitCochain U K) ≫ (β U.inclusion').app ((Ac U).obj K)
  have hc : d.map u ≫ d.map (inv u) = 𝟙 _ := by rw [← d.map_comp, IsIso.hom_inv_id, d.map_id]
  apply (cancel_mono (d.map (inv u))).mp
  calc
    _ = b := h
    _ = b ≫ (d.map u ≫ d.map (inv u)) := by
      rw [hc]
      exact (Category.comp_id b).symm
    _ = _ := by simp only [b, Category.assoc]; rfl

variable {X B : TopCat.{0}} (f : X ⟶ B) (V : Opens B)

private abbrev U := (Opens.map f).obj V
private abbrev g := restrictedMap f V
private abbrev i := (U f V).inclusion'
private abbrev j := V.inclusion'

private theorem comm : i f V ≫ f = g f V ≫ j V := by
  apply TopCat.hom_ext
  rfl

private abbrev rect := rationalPushforwardRectangleIso (i f V) (j V) (g f V) f (comm f V)
private abbrev rectD := derivedDirectImageRectangleIso (i f V) (j V) (g f V) f (comm f V)
private abbrev e := ordinaryOpenBaseChangeIso f V
private abbrev eD := derivedOpenBaseChangeIso f V
private abbrev cz := mapCochainComplexPlusCompNatIso (P (i f V)) (P f) (rect f V)
private abbrev ce := mapCochainComplexPlusCompNatIso (P f) (A V) (e f V)

private theorem openUnit_apply {Y : TopCat.{0}} (W : Opens Y) (F : RationalSheaves Y) (T : Opens Y) :
    ((a W).unit.app F).hom.app (op T) =
      F.obj.map (W.isOpenEmbedding.isOpenMap.adjunction.counit.app T).op :=
  OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TopologicalSheafRestriction.IntrinsicCech.toRestrict_app_hom_app
    Coeff F W T

private theorem pushforward_eqToIso_apply {Y T : TopCat.{0}} {p q : Y ⟶ T} (h : p = q)
    (F : RationalSheaves Y) (W : (Opens T)ᵒᵖ) :
    ((eqToIso (congrArg rationalSheafPushforward h)).hom.app F).hom.app W =
      F.obj.map (eqToHom (congrArg (fun p : Y ⟶ T => op ((Opens.map p).obj W.unop)) h)) := by
  subst q
  simp only [eqToIso_refl, Iso.refl_hom, NatTrans.id_app, eqToHom_refl, F.obj.map_id]
  let F' : (Opens T)ᵒᵖ ⥤ Coeff := ((P p).obj F).obj
  change (𝟙 F' : F' ⟶ F').app W = 𝟙 _
  rfl

private theorem ordinaryOpenBaseChange_mate (F : RationalSheaves X) :
    (a V).unit.app ((P f).obj F) ≫ (P (j V)).map ((e f V).hom.app F) =
      (P f).map ((a (U f V)).unit.app F) ≫ (rect f V).hom.app ((A (U f V)).obj F) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  have h₁ := openUnit_apply V ((P f).obj F) W.unop
  have h₂ := openUnit_apply (U f V) F ((Opens.map f).obj W.unop)
  change ((a V).unit.app ((P f).obj F)).hom.app W ≫ ((P (j V)).map ((e f V).hom.app F)).hom.app W =
    ((a (U f V)).unit.app F).hom.app (op ((Opens.map f).obj W.unop)) ≫
      ((rect f V).hom.app ((A (U f V)).obj F)).hom.app W
  let z := ((rect f V).hom.app ((A (U f V)).obj F)).hom.app W
  let L := (A (U f V)).obj F
  have hz : z = L.obj.map (eqToHom (congrArg
      (fun p : opTop (U f V) ⟶ B => op ((Opens.map p).obj W.unop)) (comm f V))) := by
    change ((𝟙 _ ≫ (eqToIso (congrArg rationalSheafPushforward (comm f V))).hom.app L ≫ 𝟙 _).hom.app W) = _
    rw [Category.comp_id, Category.id_comp]
    exact pushforward_eqToIso_apply (comm f V) L W
  rw [h₁, h₂, show ((rect f V).hom.app ((A (U f V)).obj F)).hom.app W = z from rfl, hz]
  change F.obj.map _ ≫ F.obj.map _ = F.obj.map _ ≫ F.obj.map _
  rw [← F.obj.map_comp, ← F.obj.map_comp]
  congr 1

private theorem cochainOpenBaseChange_mate (K : C X) :
    openUnitCochain V ((pc f).obj K) ≫ (pc (j V)).map ((ce f V).hom.app K) =
      (pc f).map (openUnitCochain (U f V) K) ≫ (cz f V).hom.app ((Ac (U f V)).obj K) := by
  apply (CochainComplex.Plus.ι (RationalSheaves B)).map_injective
  apply HomologicalComplex.Hom.ext
  funext n
  change (a V).unit.app ((P f).obj (K.obj.X n)) ≫ (P (j V)).map (((ce f V).hom.app K).hom.f n) =
    (P f).map ((a (U f V)).unit.app (K.obj.X n)) ≫ ((cz f V).hom.app ((Ac (U f V)).obj K)).hom.f n
  simp only [mapCochainComplexPlusCompNatIso_hom_f]
  exact ordinaryOpenBaseChange_mate f V (K.obj.X n)

private theorem derivedOpenBaseChange_mate_atInjective (K : C X) [∀ n, Injective (K.obj.X n)] :
    (aR V).unit.app ((R f).obj ((Q X).obj K)) ≫ (R (j V)).map ((eD f V).hom.app ((Q X).obj K)) =
      (R f).map ((aR (U f V)).unit.app ((Q X).obj K)) ≫
        (rectD f V).hom.app ((AR (U f V)).obj ((Q X).obj K)) := by
  let P₀ := (Q X).obj K
  let F₀ := (pc f).obj K
  let A₀ := (Ac (U f V)).obj K
  let G₀ := (Ac V).obj F₀
  let g₀ := (pc (g f V)).obj A₀
  let u := (β f).app K
  let v := (A V).rightDerivedFunctorPlusUnit.app F₀
  let w := (A (U f V)).rightDerivedFunctorPlusUnit.app K
  let b := (eD f V).hom.app P₀
  let c := (rectD f V).hom.app ((AR (U f V)).obj P₀)
  let c₀ := (rectD f V).hom.app ((Q (opTop (U f V))).obj A₀)
  let s := openUnitCochain V F₀
  let r := openUnitCochain (U f V) K
  let l := ((ce f V).hom.app K)
  let t := ((cz f V).hom.app A₀)
  let J := R (j V)
  let I := R (i f V)
  let G := R (g f V)
  let p := (β (j V)).app G₀
  let p' := (β (j V)).app g₀
  let k := (β (g f V)).app A₀
  let k' := (β (i f V)).app A₀
  let u' := (β f).app ((pc (i f V)).obj A₀)
  have hu : IsIso u := isIso_rightDerivedUnit_of_injective (P f) K
  apply (cancel_epi u).mp
  have hE : v ≫ (AR V).map u ≫ b = (Q (opTop V)).map l ≫ k ≫ G.map w :=
    derivedOpenBaseChangeIso_unit f V K
  have hI : u' ≫ (R f).map k' ≫ c₀ = (Q B).map t ≫ p' ≫ J.map k :=
    derivedDirectImageRectangleIso_unit (i f V) (j V) (g f V) f (comm f V) A₀
  have hU : u ≫ (aR V).unit.app ((R f).obj P₀) =
      (aR V).unit.app ((Q B).obj F₀) ≫ J.map ((AR V).map u) := (aR V).unit.naturality u
  have hC : (R f).map (I.map w) ≫ c = c₀ ≫ J.map (G.map w) := (rectD f V).hom.naturality w
  have hJ : p ≫ J.map ((Q (opTop V)).map l) = (Q B).map ((pc (j V)).map l) ≫ p' :=
    ((β (j V)).naturality l).symm
  have hF : u ≫ (R f).map ((Q X).map r) = (Q B).map ((pc f).map r) ≫ u' := ((β f).naturality r).symm
  have hs : (aR V).unit.app ((Q B).obj F₀) = (Q B).map s ≫ p ≫ J.map v := openDerivedUnit_normalized V F₀
  have hr : (aR (U f V)).unit.app P₀ = (Q X).map r ≫ k' ≫ I.map w := openDerivedUnit_normalized (U f V) K
  have hM := cochainOpenBaseChange_mate f V K
  calc
    _ = (Q B).map s ≫ p ≫ J.map (v ≫ (AR V).map u ≫ b) := by
      rw [← Category.assoc, hU, hs]
      simp only [J.map_comp, Category.assoc]
      rfl
    _ = (Q B).map s ≫ (p ≫ J.map ((Q (opTop V)).map l)) ≫ J.map k ≫ J.map (G.map w) := by
      rw [hE]; simp only [J.map_comp, Category.assoc]
    _ = (Q B).map (s ≫ (pc (j V)).map l) ≫ p' ≫ J.map k ≫ J.map (G.map w) := by
      rw [hJ]; simp only [(Q B).map_comp, Category.assoc]
    _ = (Q B).map ((pc f).map r) ≫ (u' ≫ (R f).map k' ≫ c₀) ≫ J.map (G.map w) := by
      rw [hM, hI]
      simp only [(Q B).map_comp, Category.assoc]
      rfl
    _ = (u ≫ (R f).map ((Q X).map r)) ≫ (R f).map k' ≫ (R f).map (I.map w) ≫ c := by
      rw [hF, hC]; simp only [Category.assoc]
    _ = _ := by
      rw [hr]
      simp only [(R f).map_comp, Category.assoc]
      rfl

/-- The native open base-change comparison and the derived rectangle of
pushforwards are mates under the two normalized open adjunctions. -/
theorem derivedOpenBaseChange_mate (K : D X) :
    (aR V).unit.app ((R f).obj K) ≫ (R (j V)).map ((eD f V).hom.app K) =
      (R f).map ((aR (U f V)).unit.app K) ≫ (rectD f V).hom.app ((AR (U f V)).obj K) := by
  let J := (InjectiveObject.ι (RationalSheaves X)).mapCochainComplexPlus
  have : (J ⋙ Q X).EssSurj := (CochainComplex.Plus.localizerMorphism (RationalSheaves X)).essSurj_of_hasRightResolutions (Q X)
  let C₀ := (J ⋙ Q X).objPreimage K
  let q := (J ⋙ Q X).objObjPreimageIso K
  let F := R f
  let A₀ := AR (U f V)
  let G := R (g f V)
  let T := R (j V)
  let L : F ⟶ (A₀ ⋙ G) ⋙ T := whiskerLeft F (aR V).unit ≫
    (Functor.associator _ _ _).inv ≫ whiskerRight (eD f V).hom T
  let M : F ⟶ (A₀ ⋙ G) ⋙ T := (Functor.leftUnitor F).inv ≫
    whiskerRight (aR (U f V)).unit F ≫ (Functor.associator _ _ _).hom ≫
      whiskerLeft A₀ (rectD f V).hom ≫ (Functor.associator _ _ _).inv
  have hL (K' : D X) : L.app K' =
      (aR V).unit.app ((R f).obj K') ≫ T.map ((eD f V).hom.app K') := by
    simp only [L, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_inv_app, Category.id_comp]
    rfl
  have hM (K' : D X) : M.app K' =
      F.map ((aR (U f V)).unit.app K') ≫ (rectD f V).hom.app (A₀.obj K') := by
    simp only [M, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_inv_app, Functor.associator_hom_app, Functor.leftUnitor_inv_app,
      Category.id_comp, Category.comp_id]
  have h (n : ℤ) : Injective ((J.obj C₀).obj.X n) := (C₀.obj.X n).property
  have h₀ : L.app ((J ⋙ Q X).obj C₀) = M.app ((J ⋙ Q X).obj C₀) := by
    rw [hL, hM]
    exact derivedOpenBaseChange_mate_atInjective f V (J.obj C₀)
  have hK : L.app K = M.app K := by
    apply (cancel_epi (F.mapIso q).hom).mp
    exact (L.naturality q.hom).trans ((congrArg (· ≫ ((A₀ ⋙ G) ⋙ T).map q.hom) h₀).trans (M.naturality q.hom).symm)
  exact (hL K).symm.trans (hK.trans (hM K))

#print axioms derivedOpenBaseChange_mate

private theorem openConstantMate {Y : TopCat.{0}} (W : Opens Y) :
    (a W).unit.app (constantRationalSheaf Y) ≫ (P W.inclusion').map (openRestrictionConstantIso W).hom =
      constantSheafRestriction W.inclusion' := by
  let YC := constantSheafΓAdj (Opens.grothendieckTopology Y) Coeff
  let WC := constantSheafΓAdj (Opens.grothendieckTopology (opTop W)) Coeff
  let q := ModuleCat.of ℚ ℚ
  let l := (rationalGlobalSections_pushforwardIso W.inclusion').hom.app (constantRationalSheaf (opTop W))
  let G₀ := (P W.inclusion').obj (constantRationalSheaf (opTop W))
  let A₀ := (YC.comp (a W)).ofNatIsoRight (rationalGlobalSections_pushforwardIso W.inclusion')
  let c := (openRestrictionConstantIso W).hom
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app A₀ WC q
  rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv] at h
  change YC.homEquiv q G₀ ((a W).homEquiv _ _ c) ≫ l = WC.unit.app q at h
  have hu : (a W).unit.app (constantRationalSheaf Y) ≫ (P W.inclusion').map c =
      (a W).homEquiv (constantRationalSheaf Y) (constantRationalSheaf (opTop W)) c :=
    (Adjunction.homEquiv_unit (a W) _ _ c).symm
  rw [hu]
  apply (YC.homEquiv q G₀).injective
  apply (cancel_mono l).mp
  calc
    _ = WC.unit.app q := h
    _ = _ := by
      let k := (rationalGlobalSections_pushforwardIso W.inclusion').app (constantRationalSheaf (opTop W))
      change WC.unit.app q = YC.homEquiv q G₀ ((YC.homEquiv q G₀).symm (WC.unit.app q ≫ k.inv)) ≫ k.hom
      rw [Equiv.apply_symm_apply, Category.assoc, k.inv_hom_id]
      exact (Category.comp_id _).symm

private abbrev c₀ (Y : TopCat.{0}) : C Y :=
  ⟨(CochainComplex.singleFunctor _ 0).obj (constantRationalSheaf Y), ⟨0, inferInstance⟩⟩

private def singleMapIso {C₀ D₀ : Type*} [Category C₀] [Category D₀] [Abelian C₀] [Abelian D₀]
    (F : C₀ ⥤ D₀) [F.Additive] (A₀ : C₀) :
    F.mapCochainComplexPlus.obj ⟨(CochainComplex.singleFunctor _ 0).obj A₀, ⟨0, inferInstance⟩⟩ ≅
      ⟨(CochainComplex.singleFunctor _ 0).obj (F.obj A₀), ⟨0, inferInstance⟩⟩ :=
  (CochainComplex.Plus.fullyFaithfulι _).preimageIso
    ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).app A₀)

private def openConstantCochainIso {Y : TopCat.{0}} (W : Opens Y) : (Ac W).obj (c₀ Y) ≅ c₀ (opTop W) :=
  (CochainComplex.Plus.fullyFaithfulι _).preimageIso
    ((HomologicalComplex.singleMapHomologicalComplex (A W) (.up ℤ) 0).app (constantRationalSheaf Y) ≪≫
      (CochainComplex.singleFunctor _ 0).mapIso (openRestrictionConstantIso W))

private def constantRestrictionCochain {Y Z : TopCat.{0}} (p : Y ⟶ Z) : c₀ Z ⟶ (pc p).obj (c₀ Y) :=
  ⟨(CochainComplex.singleFunctor _ 0).map (constantSheafRestriction p)⟩ ≫
    (singleMapIso (P p) (constantRationalSheaf Y)).inv

private theorem openConstantCochainMate {Y : TopCat.{0}} (W : Opens Y) :
    openUnitCochain W (c₀ Y) ≫ (pc W.inclusion').map (openConstantCochainIso W).hom =
      constantRestrictionCochain W.inclusion' := by
  apply (CochainComplex.Plus.ι (RationalSheaves Y)).map_injective
  apply HomologicalComplex.Hom.ext
  funext n
  by_cases hn : n = 0
  · subst n
    let F := A W
    let G := P W.inclusion'
    let u := (singleObjXSelf (.up ℤ) 0 (constantRationalSheaf Y)).hom
    let v := (singleObjXSelf (.up ℤ) 0 (constantRationalSheaf (opTop W))).inv
    let m := (openRestrictionConstantIso W).hom
    let k := (constantRationalSheaf Y)
    let d := constantSheafRestriction W.inclusion'
    have hu : ((a W).unit.app ((c₀ Y).obj.X 0)) ≫ G.map (F.map u) = u ≫ (a W).unit.app k :=
      ((a W).unit.naturality u).symm
    have he : ((openConstantCochainIso W).hom).hom.f 0 = F.map u ≫ m ≫ v := by
      change (((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).app k).hom ≫
        (CochainComplex.singleFunctor _ 0).map m).f 0 = _
      simp only [HomologicalComplex.comp_f, Iso.app_hom, HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
        CochainComplex.singleFunctor, HomologicalComplex.single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc]
      rfl
    have hd : (constantRestrictionCochain W.inclusion').hom.f 0 = u ≫ d ≫ G.map v := by
      change ((CochainComplex.singleFunctor _ 0).map d ≫
        ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).app (constantRationalSheaf (opTop W))).inv).f 0 = _
      simp only [HomologicalComplex.comp_f, Iso.app_inv, HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
        CochainComplex.singleFunctor, HomologicalComplex.single_map_f_self, Category.assoc]
      let l := singleObjXSelf (.up ℤ) 0 (G.obj (constantRationalSheaf (opTop W)))
      change u ≫ d ≫ l.inv ≫ l.hom ≫ G.map v = u ≫ d ≫ G.map v
      rw [l.inv_hom_id_assoc]
    change (a W).unit.app ((c₀ Y).obj.X 0) ≫ G.map ((openConstantCochainIso W).hom.hom.f 0) =
      (constantRestrictionCochain W.inclusion').hom.f 0
    rw [hd, he, G.map_comp, G.map_comp]
    calc
      _ = ((a W).unit.app ((c₀ Y).obj.X 0) ≫ G.map (F.map u)) ≫ G.map m ≫ G.map v := by
        simp only [Category.assoc]
      _ = _ := by rw [hu, Category.assoc u, ← Category.assoc _ (G.map m), openConstantMate W]
  · apply ((P W.inclusion').map_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0
      (constantRationalSheaf (opTop W)) n hn)).eq_of_tgt

private def openDerivedConstantIso {Y : TopCat.{0}} (W : Opens Y) :
    (AR W).obj (constantRationalComplex Y) ≅ constantRationalComplex (opTop W) :=
  rightDerivedSingleTransport (A W) (openRestrictionConstantIso W) 0

private theorem openDerivedConstantMate {Y : TopCat.{0}} (W : Opens Y) :
    (aR W).unit.app (constantRationalComplex Y) ≫ (R W.inclusion').map (openDerivedConstantIso W).hom =
      derivedConstantRestriction W.inclusion' := by
  let K := c₀ Y
  let L := c₀ (opTop W)
  let J := R W.inclusion'
  let u := (A W).rightDerivedFunctorPlusUnit.app K
  let : IsIso u := isIso_rightDerivedUnit_of_exact (A W) K
  let v := (openDerivedConstantIso W).hom
  let s := (openConstantCochainIso W).hom
  have hv : u ≫ v = (Q (opTop W)).map s := by
    change u ≫ inv u ≫ (Q (opTop W)).map s = _
    exact IsIso.hom_inv_id_assoc u _
  have h := openDerivedUnit_normalized W K
  have hβ : (β W.inclusion').app ((Ac W).obj K) ≫ J.map ((Q (opTop W)).map s) =
      (Q Y).map ((pc W.inclusion').map s) ≫ (β W.inclusion').app L := ((β W.inclusion').naturality s).symm
  change (aR W).unit.app ((Q Y).obj K) ≫ J.map v = _
  rw [h]
  calc
    _ = (Q Y).map (openUnitCochain W K) ≫ (β W.inclusion').app ((Ac W).obj K) ≫ J.map (u ≫ v) := by
      simp only [J.map_comp, Category.assoc]
      rfl
    _ = (Q Y).map (openUnitCochain W K) ≫ (Q Y).map ((pc W.inclusion').map s) ≫ (β W.inclusion').app L := by
      rw [hv, hβ]
    _ = (Q Y).map (constantRestrictionCochain W.inclusion') ≫ (β W.inclusion').app L := by
      rw [← (Q Y).map_comp_assoc, openConstantCochainMate W]
    _ = _ := by
      change (Q Y).map (_ ≫ _) ≫ _ = _
      rw [(Q Y).map_comp_assoc]
      rfl

private theorem directImageConstantOpenBaseChange_mate :
    (aR V).homEquiv (directImageConstant f) (directImageConstant (g f V))
      (directImageConstantOpenBaseChangeIso f V).hom =
    (R f).map (derivedConstantRestriction (i f V)) ≫ (rectD f V).hom.app (constantRationalComplex (opTop (U f V))) := by
  let X₀ := constantRationalComplex X
  let U₀ := constantRationalComplex (opTop (U f V))
  let J := R (j V)
  let I := R (i f V)
  let G := R (g f V)
  let p := (openDerivedConstantIso (U f V)).hom
  let r := (aR (U f V)).unit.app X₀
  let k := (eD f V).hom.app X₀
  let m := (rectD f V).hom.app ((AR (U f V)).obj X₀)
  let l := (rectD f V).hom.app U₀
  have h := derivedOpenBaseChange_mate f V X₀
  have hn : (R f).map (I.map p) ≫ l = m ≫ J.map (G.map p) := (rectD f V).hom.naturality p
  rw [Adjunction.homEquiv_unit]
  change (aR V).unit.app ((R f).obj X₀) ≫ J.map (k ≫ G.map p) = _
  rw [J.map_comp, ← Category.assoc, h]
  calc
    _ = (R f).map r ≫ (m ≫ J.map (G.map p)) := Category.assoc _ _ _
    _ = (R f).map (r ≫ I.map p) ≫ l := by rw [← hn, ← (R f).map_comp_assoc]
    _ = _ := by rw [openDerivedConstantMate]

private theorem globalRestriction_rectangle :
    (derivedRationalGlobalSections B).map ((aR V).homEquiv (directImageConstant f) (directImageConstant (g f V))
      (directImageConstantOpenBaseChangeIso f V).hom) ≫
      (derivedSections_pushforwardIso (j V)).hom.app (directImageConstant (g f V)) ≫
      (derivedSections_pushforwardIso (g f V)).hom.app (constantRationalComplex (opTop (U f V))) =
    (derivedSections_pushforwardIso f).hom.app (constantRationalComplex X) ≫
      rationalSectionsRestriction (i f V) (U f V).isOpenEmbedding := by
  let X₀ := constantRationalComplex X
  let U₀ := constantRationalComplex (opTop (U f V))
  let c := derivedConstantRestriction (i f V)
  let BΓ := derivedRationalGlobalSections B
  let XΓ := derivedRationalGlobalSections X
  let θ := (derivedSections_pushforwardIso f).hom
  let b := (rectD f V).hom.app U₀
  let T := (derivedSections_pushforwardIso (j V)).hom.app (directImageConstant (g f V))
  let E := (derivedSections_pushforwardIso (g f V)).hom.app U₀
  let A := (derivedSections_pushforwardIso (i f V)).hom.app U₀
  have hR : θ.app ((R (i f V)).obj U₀) ≫ A = BΓ.map b ≫ T ≫ E :=
    derivedSections_pushforwardIso_rectangle (i f V) (j V) (g f V) f (comm f V) U₀
  have hN : BΓ.map ((R f).map c) ≫ θ.app ((R (i f V)).obj U₀) = θ.app X₀ ≫ XΓ.map c := θ.naturality c
  rw [directImageConstantOpenBaseChange_mate f V]
  change BΓ.map ((R f).map c ≫ b) ≫ T ≫ E = θ.app X₀ ≫ (XΓ.map c ≫ A)
  calc
    _ = BΓ.map ((R f).map c) ≫ (BΓ.map b ≫ T ≫ E) := by rw [BΓ.map_comp, Category.assoc]
    _ = (BΓ.map ((R f).map c) ≫ θ.app ((R (i f V)).obj U₀)) ≫ A := by rw [← hR, Category.assoc]
    _ = _ := by rw [hN, Category.assoc]

/-- The cohomology restriction obtained from the native open base-change
mate equals the independently defined restriction on the total space. -/
theorem compactToOpenLerayRestriction_eq_totalRestriction (n : ℤ) :
    compactToOpenLerayRestriction f V n ≫
      (hypercohomology_pushforwardIso (g f V) n (constantRationalComplex (opTop (U f V)))).hom =
    (hypercohomology_pushforwardIso f n (constantRationalComplex X)).hom ≫
      restrictCohomology (i f V) (U f V).isOpenEmbedding n := by
  let H := DerivedCategory.Plus.homologyFunctor Coeff n
  have h := congrArg H.map (globalRestriction_rectangle f V)
  simp only [H.map_comp] at h
  exact (Category.assoc _ _ _).trans h

private abbrev Γ := rationalGlobalSections
private abbrev ΓD := derivedRationalGlobalSections
private abbrev Qm := DerivedCategory.Plus.Q (C := Coeff)

private theorem openImageTop {X : TopCat.{0}} (W : Opens X) : W.isOpenEmbedding.functor.obj ⊤ = W := by
  ext x
  constructor
  · rintro ⟨u, _, rfl⟩
    exact u.property
  · intro hx
    exact ⟨⟨x,hx⟩,by trivial,rfl⟩

/-- Global sections on the open have their literal values as sections of
the original sheaf over that open. -/
def openGlobalSectionsIso {X : TopCat.{0}} (W : Opens X) :
    A W ⋙ Γ (opTop W) ≅ rationalSheafSections W := by
  refine Functor.isoWhiskerLeft (A W) (rationalGlobalSections_topIso (opTop W)) ≪≫ ?_
  refine NatIso.ofComponents (fun F => F.obj.mapIso (eqToIso (congrArg op (openImageTop W)))) ?_
  intro F G u
  change u.hom.app (op (W.isOpenEmbedding.functor.obj ⊤)) ≫ _ = _ ≫ u.hom.app (op W)
  exact (u.hom.naturality (eqToHom (congrArg op (openImageTop W)))).symm

/-- The open restriction unit on global sections is ordinary restriction
from the whole space to the specified open, with its original orientation. -/
theorem openGlobalSectionsIso_unit {X : TopCat.{0}} (W : Opens X) (F : RationalSheaves X) :
    (Γ X).map ((a W).unit.app F) ≫
      (rationalGlobalSections_pushforwardIso W.inclusion').hom.app ((A W).obj F) ≫
      (openGlobalSectionsIso W).hom.app F =
    (rationalGlobalSections_topIso X).hom.app F ≫ F.obj.map ((homOfLE (le_top : W ≤ ⊤)).op) := by
  let tx := (rationalGlobalSections_topIso X)
  let tw := (rationalGlobalSections_topIso (opTop W)).app ((A W).obj F)
  let u := (a W).unit.app F
  let j := W.isOpenEmbedding.functor
  let d := eqToHom (congrArg op (openImageTop W))
  have hn : (Γ X).map u ≫ tx.hom.app ((P W.inclusion').obj ((A W).obj F)) =
      tx.hom.app F ≫ u.hom.app (op ⊤) := tx.hom.naturality u
  change (Γ X).map u ≫ (tx.hom.app ((P W.inclusion').obj ((A W).obj F)) ≫ tw.inv) ≫
    tw.hom ≫ F.obj.map d = tx.hom.app F ≫ _
  simp only [Category.assoc, tw.inv_hom_id_assoc]
  rw [← Category.assoc ((Γ X).map u), hn]
  change (tx.hom.app F ≫ u.hom.app (op ⊤)) ≫ F.obj.map d = _
  rw [Category.assoc, openUnit_apply W F ⊤, ← Functor.map_comp]
  congr 2

private abbrev sectionComplex {X : TopCat.{0}} (W : Opens X) :=
  (rationalSheafSections W).mapCochainComplexPlus

local instance {X : TopCat.{0}} (W : Opens X) : (rationalSheafSections W).Additive where
  map_add := rfl

/-- The chosen global sections model on the whole space. -/
def topGlobalSectionCochainIso {X : TopCat.{0}} (K : C X) :
    (Γ X).mapCochainComplexPlus.obj K ≅ (sectionComplex (⊤ : Opens X)).obj K :=
  (CochainComplex.Plus.fullyFaithfulι Coeff).preimageIso
    ((NatIso.mapHomologicalComplex (show Γ X ≅ rationalSheafSections (⊤ : Opens X) from
      rationalGlobalSections_topIso X) (.up ℤ)).app K.obj)

/-- Termwise global sections on the restricted model are termwise sections
of the original model over the specified open. -/
def openGlobalSectionCochainIso {X : TopCat.{0}} (W : Opens X) (K : C X) :
    (Γ (opTop W)).mapCochainComplexPlus.obj ((Ac W).obj K) ≅ (sectionComplex W).obj K :=
  (mapCochainComplexPlusCompNatIso (A W) (Γ (opTop W)) (openGlobalSectionsIso W)).app K

/-- The ordinary restriction of the original termwise sections from the
whole space to the chosen open. -/
def topSectionCochainRestriction {X : TopCat.{0}} (W : Opens X) (K : C X) :
    (sectionComplex (⊤ : Opens X)).obj K ⟶ (sectionComplex W).obj K := by
  refine ⟨⟨fun n => (K.obj.X n).obj.map ((homOfLE (le_top : W ≤ ⊤)).op), ?_⟩⟩
  intro n m _
  exact (K.obj.d n m).hom.naturality ((homOfLE (le_top : W ≤ ⊤)).op)

/-- On a cochain model, global restriction to an open is the ordinary
adjunction unit followed by the global sections comparison. -/
def openGlobalSectionCochainRestriction {X : TopCat.{0}} (W : Opens X) (K : C X) :
    (Γ X).mapCochainComplexPlus.obj K ⟶ (Γ (opTop W)).mapCochainComplexPlus.obj ((Ac W).obj K) :=
  (Γ X).mapCochainComplexPlus.map (openUnitCochain W K) ≫
    (mapCochainComplexPlusCompNatIso (P W.inclusion') (Γ X)
      (rationalGlobalSections_pushforwardIso W.inclusion')).hom.app ((Ac W).obj K)

/-- The cochain map associated to the derived adjunction is termwise
ordinary restriction on the original sheaf complex. -/
theorem openGlobalSectionCochainRestriction_normalized {X : TopCat.{0}} (W : Opens X) (K : C X) :
    openGlobalSectionCochainRestriction W K ≫ (openGlobalSectionCochainIso W K).hom =
      (topGlobalSectionCochainIso K).hom ≫ topSectionCochainRestriction W K := by
  apply (CochainComplex.Plus.ι Coeff).map_injective
  apply HomologicalComplex.Hom.ext
  funext n
  change (Γ X).map ((a W).unit.app (K.obj.X n)) ≫
    (rationalGlobalSections_pushforwardIso W.inclusion').hom.app ((A W).obj (K.obj.X n)) ≫
    (openGlobalSectionsIso W).hom.app (K.obj.X n) = _
  exact openGlobalSectionsIso_unit W (K.obj.X n)

private theorem derivedOpenGlobalUnitCochain {X : TopCat.{0}} (W : Opens X) (K : C X) :
    (Γ X).rightDerivedFunctorPlusUnit.app K ≫
      (ΓD X).map ((aR W).unit.app ((Q X).obj K)) ≫
      (derivedSections_pushforwardIso W.inclusion').hom.app ((AR W).obj ((Q X).obj K)) =
    Qm.map (openGlobalSectionCochainRestriction W K) ≫
      (Γ (opTop W)).rightDerivedFunctorPlusUnit.app ((Ac W).obj K) ≫
      (ΓD (opTop W)).map ((A W).rightDerivedFunctorPlusUnit.app K) := by
  let J := opTop W
  let L := (Ac W).obj K
  let u := (A W).rightDerivedFunctorPlusUnit.app K
  let θ := (derivedSections_pushforwardIso W.inclusion').hom
  let b := (β W.inclusion').app L
  let w := openUnitCochain W K
  let γx := (Γ X).rightDerivedFunctorPlusUnit
  let γj := (Γ J).rightDerivedFunctorPlusUnit
  let c := (mapCochainComplexPlusCompNatIso (P W.inclusion') (Γ X)
    (rationalGlobalSections_pushforwardIso W.inclusion')).hom.app L
  have hθ : (ΓD X).map ((R W.inclusion').map u) ≫ θ.app _ = θ.app ((Q J).obj L) ≫ (ΓD J).map u :=
    θ.naturality u
  have hγ : γx.app K ≫ (ΓD X).map ((Q X).map w) =
    Qm.map ((Γ X).mapCochainComplexPlus.map w) ≫ γx.app ((pc W.inclusion').obj L) :=
    (γx.naturality w).symm
  have hb : γx.app ((pc W.inclusion').obj L) ≫ (ΓD X).map b ≫ θ.app ((Q J).obj L) =
    Qm.map c ≫ γj.app L := derivedSections_pushforwardIso_unit W.inclusion' L
  rw [openDerivedUnit_normalized]
  change γx.app K ≫ (ΓD X).map ((Q X).map w ≫ b ≫ (R W.inclusion').map u) ≫ θ.app _ = _
  simp only [Functor.map_comp, Category.assoc]
  rw [hθ, reassoc_of% hγ, reassoc_of% hb]
  change Qm.map ((Γ X).mapCochainComplexPlus.map w) ≫
    Qm.map c ≫ γj.app L ≫ (ΓD J).map u =
      Qm.map (((Γ X).mapCochainComplexPlus.map w) ≫ c) ≫ γj.app L ≫ (ΓD J).map u
  rw [Qm.map_comp, Category.assoc]

/-- The restricted cochain complex still resolves the actual constant
complex on the open, with the original augmentation. -/
def restrictedOpenResolutionIso {X : TopCat.{0}} (W : Opens X) {K : C X}
    (a₀ : (Q X).obj K ≅ constantRationalComplex X) :
    (Q (opTop W)).obj ((Ac W).obj K) ≅ constantRationalComplex (opTop W) :=
  @asIso _ _ _ _ ((A W).rightDerivedFunctorPlusUnit.app K) (isIso_rightDerivedUnit_of_exact (A W) K) ≪≫
    (AR W).mapIso a₀ ≪≫ openDerivedConstantIso W

/-- The actual rational sheaf restriction agrees with cochain restriction
on any chosen ambient model of the constant complex. Both comparisons
carry the original augmentation. -/
theorem rationalSectionsRestriction_cochainModel {X : TopCat.{0}} (W : Opens X) {K : C X}
    (a₀ : (Q X).obj K ≅ constantRationalComplex X) :
    (Γ X).rightDerivedFunctorPlusUnit.app K ≫ (ΓD X).map a₀.hom ≫
      rationalSectionsRestriction W.inclusion' W.isOpenEmbedding =
    Qm.map (openGlobalSectionCochainRestriction W K) ≫
      (Γ (opTop W)).rightDerivedFunctorPlusUnit.app ((Ac W).obj K) ≫
      (ΓD (opTop W)).map (restrictedOpenResolutionIso W a₀).hom := by
  let J := opTop W
  let L := (Ac W).obj K
  let G := ΓD X
  let F := ΓD J
  let r := (aR W).unit
  let m := (openDerivedConstantIso W).hom
  let v := (AR W).map a₀.hom ≫ m
  let u := (A W).rightDerivedFunctorPlusUnit.app K
  let θ := (derivedSections_pushforwardIso W.inclusion').hom
  let γx := (Γ X).rightDerivedFunctorPlusUnit.app K
  let γj := (Γ J).rightDerivedFunctorPlusUnit.app L
  let c := Qm.map (openGlobalSectionCochainRestriction W K)
  have hr : a₀.hom ≫ r.app (constantRationalComplex X) =
      r.app ((Q X).obj K) ≫ (R W.inclusion').map ((AR W).map a₀.hom) := r.naturality a₀.hom
  have h₀ : a₀.hom ≫ derivedConstantRestriction W.inclusion' = r.app ((Q X).obj K) ≫ (R W.inclusion').map v := by
    rw [← openDerivedConstantMate W]
    change a₀.hom ≫ r.app (constantRationalComplex X) ≫ (R W.inclusion').map m = _
    rw [← Category.assoc, hr, Category.assoc, ← Functor.map_comp]
  have hθ : G.map ((R W.inclusion').map v) ≫ θ.app _ = θ.app _ ≫ F.map v := θ.naturality v
  have hh := derivedOpenGlobalUnitCochain W K
  change γx ≫ G.map a₀.hom ≫ G.map (derivedConstantRestriction W.inclusion') ≫ θ.app (constantRationalComplex J) =
    c ≫ γj ≫ F.map (u ≫ v)
  rw [← G.map_comp_assoc, h₀, G.map_comp, Category.assoc, hθ]
  change γx ≫ G.map (r.app ((Q X).obj K)) ≫ θ.app _ ≫ F.map v = _
  rw [reassoc_of% hh]
  exact congrArg (fun t => c ≫ γj ≫ t) (F.map_comp u v).symm

#print axioms compactToOpenLerayRestriction_eq_totalRestriction
#print axioms rationalSectionsRestriction_cochainModel

end

end MumfordUpstream.RationalOpenBaseChangeMate
