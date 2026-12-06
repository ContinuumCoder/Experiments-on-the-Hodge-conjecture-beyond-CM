import MumfordUpstream.CubicAmbientTopology

/-! # The deck sign and the actual cubic localization arrow -/

namespace MumfordUpstream.CubicSupportSignArrow

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open MumfordUpstream.CubicAmbientTopology

noncomputable section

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

private abbrev j := ambientComplementInclusion
private abbrev X := ambientTop
private abbrev U := (TopologicalSpace.Opens.toTopCat X).obj ambientComplement
private abbrev e : X ≅ X := TopCat.isoOfHomeo ambientSignHomeomorphism
private abbrev u : U ≅ U := TopCat.isoOfHomeo ambientComplementSignHomeomorphism

private theorem comm : j ≫ e.hom = u.hom ≫ j := rfl

private abbrev J := rationalSheafPushforward j
private abbrev E := rationalSheafPushforward e.hom
private abbrev S := rationalSheafPushforward u.hom
private abbrev cj := constantSheafRestriction j
private abbrev ce := rationalSheafPushforwardConstantIso e
private abbrev cs := rationalSheafPushforwardConstantIso u

private theorem constantSquare : ce.inv ≫ E.map cj = cj ≫ J.map cs.inv := by
  change rationalConstantSheafMap e.hom ≫ E.map (rationalConstantSheafMap j) =
    rationalConstantSheafMap j ≫ J.map (rationalConstantSheafMap u.hom)
  have h : rationalConstantSheafMap e.hom ≫ E.map (rationalConstantSheafMap j) =
      rationalConstantSheafMap (j ≫ e.hom) := by
    let a := rationalConstantSheafMap e.hom
    let b := E.map (rationalConstantSheafMap j)
    calc
      _ = a ≫ b ≫ 𝟙 (E.obj (J.obj (constantRationalSheaf U))) := congrArg (a ≫ ·) (Category.comp_id b).symm
      _ = _ := rationalConstantSheafMap_comp j e.hom
  have k : rationalConstantSheafMap j ≫ J.map (rationalConstantSheafMap u.hom) =
      rationalConstantSheafMap (u.hom ≫ j) := by
    let a := rationalConstantSheafMap j
    let b := J.map (rationalConstantSheafMap u.hom)
    calc
      _ = a ≫ b ≫ 𝟙 (J.obj (S.obj (constantRationalSheaf U))) := congrArg (a ≫ ·) (Category.comp_id b).symm
      _ = _ := rationalConstantSheafMap_comp u.hom j
  exact h.trans k.symm

private abbrev K₀ {C : Type*} [Category C] [Abelian C] (A : C) : CochainComplex.Plus C :=
  ⟨(CochainComplex.singleFunctor C 0).obj A, ⟨0, inferInstance⟩⟩

private abbrev x := K₀ (constantRationalSheaf X)
private abbrev y := K₀ (constantRationalSheaf U)
private abbrev QX := DerivedCategory.Plus.Q (C := RationalSheaves X)
private abbrev QU := DerivedCategory.Plus.Q (C := RationalSheaves U)

private abbrev singleMapIso {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] (A : C) : F.mapCochainComplexPlus.obj (K₀ A) ≅ K₀ (F.obj A) :=
  (CochainComplex.Plus.fullyFaithfulι D).preimageIso ((singleMapHomologicalComplex F (.up ℤ) 0).app A)

private def q : x ⟶ J.mapCochainComplexPlus.obj y :=
  ⟨(CochainComplex.singleFunctor _ 0).map cj⟩ ≫ (singleMapIso J (constantRationalSheaf U)).inv

private def p : x ⟶ E.mapCochainComplexPlus.obj x :=
  ⟨(CochainComplex.singleFunctor _ 0).map ce.inv⟩ ≫ (singleMapIso E (constantRationalSheaf X)).inv

private def r : y ⟶ S.mapCochainComplexPlus.obj y :=
  ⟨(CochainComplex.singleFunctor _ 0).map cs.inv⟩ ≫ (singleMapIso S (constantRationalSheaf U)).inv

private theorem cochainSquare : p ≫ E.mapCochainComplexPlus.map q = q ≫ J.mapCochainComplexPlus.map r := by
  apply (CochainComplex.Plus.ι (RationalSheaves X)).map_injective
  apply HomologicalComplex.Hom.ext
  funext n
  let tE := (singleMapHomologicalComplex E (.up ℤ) 0).app (constantRationalSheaf X)
  let tJ := (singleMapHomologicalComplex J (.up ℤ) 0).app (constantRationalSheaf U)
  let tS := (singleMapHomologicalComplex S (.up ℤ) 0).app (constantRationalSheaf U)
  change (((CochainComplex.singleFunctor _ 0).map ce.inv ≫ tE.inv) ≫
      (E.mapHomologicalComplex _).map ((CochainComplex.singleFunctor _ 0).map cj ≫ tJ.inv)).f n =
    (((CochainComplex.singleFunctor _ 0).map cj ≫ tJ.inv) ≫
      (J.mapHomologicalComplex _).map ((CochainComplex.singleFunctor _ 0).map cs.inv ≫ tS.inv)).f n
  by_cases hn : n = 0
  · subst n
    simp only [Functor.map_comp, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, tE, tJ, tS,
      Iso.app_inv, singleMapHomologicalComplex_inv_app_self, CochainComplex.singleFunctor,
      HomologicalComplex.single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc, Iso.map_inv_hom_id_assoc]
    let x₀ := singleObjXSelf (.up ℤ) 0 (constantRationalSheaf X)
    let y₀ := singleObjXSelf (.up ℤ) 0 (constantRationalSheaf U)
    change x₀.hom ≫ ce.inv ≫ E.map cj ≫ E.map (J.map y₀.inv) =
      x₀.hom ≫ cj ≫ J.map cs.inv ≫ J.map (S.map y₀.inv)
    have h := congrArg (fun d => x₀.hom ≫ d ≫ E.map (J.map y₀.inv)) constantSquare
    calc
      _ = x₀.hom ≫ (ce.inv ≫ E.map cj) ≫ E.map (J.map y₀.inv) := by simp only [Category.assoc]
      _ = x₀.hom ≫ (cj ≫ J.map cs.inv) ≫ E.map (J.map y₀.inv) := h
      _ = x₀.hom ≫ cj ≫ J.map cs.inv ≫ E.map (J.map y₀.inv) := by simp only [Category.assoc]
      _ = _ := rfl
  · apply ((J ⋙ E).map_isZero (isZero_single_obj_X (.up ℤ) 0 (constantRationalSheaf U) n hn)).eq_of_tgt

private theorem restriction_normalized : derivedConstantRestriction j = QX.map q ≫ J.rightDerivedFunctorPlusUnit.app y := by
  let a : x ⟶ K₀ (J.obj (constantRationalSheaf U)) := ⟨(CochainComplex.singleFunctor _ 0).map cj⟩
  let b := (singleMapIso J (constantRationalSheaf U)).inv
  exact (Functor.map_comp_assoc QX a b (J.rightDerivedFunctorPlusUnit.app y)).symm

private theorem e_normalized : (derivedRationalPushforwardConstantIso e).inv = QX.map p ≫ E.rightDerivedFunctorPlusUnit.app x := by
  rfl

private theorem u_normalized : (derivedRationalPushforwardConstantIso u).inv = QU.map r ≫ S.rightDerivedFunctorPlusUnit.app y := by
  rfl

private abbrev square := derivedRationalPushforwardSquareIso j j u e comm

@[reassoc]
private theorem square_normalized (K : CochainComplex.Plus (RationalSheaves U)) :
    E.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj K) ≫
      E.rightDerivedFunctorPlus.map (J.rightDerivedFunctorPlusUnit.app K) ≫ square.hom.app (QU.obj K) =
    J.rightDerivedFunctorPlusUnit.app (S.mapCochainComplexPlus.obj K) ≫
      J.rightDerivedFunctorPlus.map (S.rightDerivedFunctorPlusUnit.app K) := by
  let a := rightDerivedCompositionIsoOfExact J E
  let b := rightDerivedNatIso (Iso.refl (J ⋙ E))
  let c := rightDerivedCompositionIsoOfPreservesInjectives S J
  let h := E.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj K)
  let i := E.rightDerivedFunctorPlus.map (J.rightDerivedFunctorPlusUnit.app K)
  let v := (J ⋙ E).rightDerivedFunctorPlusUnit.app K
  have ha : h ≫ i ≫ a.inv.app (QU.obj K) = v := by
    calc
      _ = (h ≫ i) ≫ a.inv.app (QU.obj K) := (Category.assoc _ _ _).symm
      _ = (v ≫ a.hom.app (QU.obj K)) ≫ a.inv.app (QU.obj K) :=
        congrArg (· ≫ a.inv.app (QU.obj K)) (rightDerivedCompositionOfExact_unit_app J E K).symm
      _ = _ := (Category.assoc _ _ _).trans
        ((congrArg (v ≫ ·) ((a.app (QU.obj K)).hom_inv_id)).trans (Category.comp_id v))
  have hb : v ≫ b.hom.app (QU.obj K) = v := rightDerivedNatIso_refl_unit_app (J ⋙ E) K
  let h' := J.rightDerivedFunctorPlusUnit.app (S.mapCochainComplexPlus.obj K)
  let i' := J.rightDerivedFunctorPlus.map (S.rightDerivedFunctorPlusUnit.app K)
  have hc : v ≫ c.hom.app (QU.obj K) = h' ≫ i' :=
    rightDerivedCompositionOfPreservesInjectives_unit_app S J K
  calc
    _ = (h ≫ i ≫ a.inv.app (QU.obj K)) ≫ b.hom.app (QU.obj K) ≫ c.hom.app (QU.obj K) := by
      change h ≫ i ≫ a.inv.app (QU.obj K) ≫ b.hom.app (QU.obj K) ≫ c.hom.app (QU.obj K) = _
      simp only [Category.assoc]
    _ = (v ≫ b.hom.app (QU.obj K)) ≫ c.hom.app (QU.obj K) :=
      (congrArg (· ≫ b.hom.app (QU.obj K) ≫ c.hom.app (QU.obj K)) ha).trans (Category.assoc _ _ _).symm
    _ = v ≫ c.hom.app (QU.obj K) := congrArg (· ≫ c.hom.app (QU.obj K)) hb
    _ = _ := hc

/-- The actual deck transformations and constant-sheaf restriction form a
commutative square in derived rational sheaves on the compact cubic ambient space. -/
theorem compactCubicSignRestriction_square :
    (derivedRationalPushforwardConstantIso e).inv ≫
      (derivedRationalPushforward e.hom).map (derivedConstantRestriction j) ≫
      square.hom.app (constantRationalComplex U) =
    derivedConstantRestriction j ≫ (derivedRationalPushforward j).map (derivedRationalPushforwardConstantIso u).inv := by
  rw [restriction_normalized, e_normalized, u_normalized]
  let RE := E.rightDerivedFunctorPlus
  let RJ := J.rightDerivedFunctorPlus
  let i := E.rightDerivedFunctorPlusUnit.app x
  let k := E.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj y)
  let v := J.rightDerivedFunctorPlusUnit.app y
  let w := J.rightDerivedFunctorPlusUnit.app (S.mapCochainComplexPlus.obj y)
  let z := S.rightDerivedFunctorPlusUnit.app y
  let d := square.hom.app (QU.obj y)
  let qE := E.mapCochainComplexPlus.map q
  let rJ := J.mapCochainComplexPlus.map r
  have hn : QX.map qE ≫ k = i ≫ RE.map (QX.map q) := E.rightDerivedFunctorPlusUnit.naturality q
  have hm : QX.map rJ ≫ w = v ≫ RJ.map (QU.map r) := J.rightDerivedFunctorPlusUnit.naturality r
  have hs : k ≫ RE.map v ≫ d = w ≫ RJ.map z := square_normalized y
  change (QX.map p ≫ i) ≫ RE.map (QX.map q ≫ v) ≫ d = (QX.map q ≫ v) ≫ RJ.map (QU.map r ≫ z)
  calc
    _ = QX.map p ≫ (i ≫ RE.map (QX.map q)) ≫ RE.map v ≫ d := by
      rw [RE.map_comp]; simp only [Category.assoc]
    _ = QX.map p ≫ (QX.map qE ≫ k) ≫ RE.map v ≫ d := congrArg (fun a => QX.map p ≫ a ≫ RE.map v ≫ d) hn.symm
    _ = QX.map (p ≫ qE) ≫ (k ≫ RE.map v ≫ d) := by rw [QX.map_comp p qE]; simp only [Category.assoc]
    _ = QX.map (p ≫ qE) ≫ (w ≫ RJ.map z) := congrArg (QX.map (p ≫ qE) ≫ ·) hs
    _ = QX.map (q ≫ rJ) ≫ (w ≫ RJ.map z) := congrArg (fun a => QX.map a ≫ (w ≫ RJ.map z)) cochainSquare
    _ = QX.map q ≫ (QX.map rJ ≫ w) ≫ RJ.map z := by rw [QX.map_comp q rJ]; simp only [Category.assoc]
    _ = QX.map q ≫ (v ≫ RJ.map (QU.map r)) ≫ RJ.map z := congrArg (fun a => QX.map q ≫ a ≫ RJ.map z) hm
    _ = _ := by rw [RJ.map_comp]; simp only [Category.assoc]

#print axioms compactCubicSignRestriction_square

/-- The deck action lifts to the distinguished triangle defining the native
support complex. Its maps on the constant and complement complexes are prescribed
by the standard derived direct image comparisons. -/
def compactCubicSupportSignTriangleIso :
    (openSupportSheafTriangle j).triangle ≅
      (derivedRationalPushforward e.hom).mapTriangle.obj (openSupportSheafTriangle j).triangle := by
  let T := (openSupportSheafTriangle j).triangle
  let F := derivedRationalPushforward e.hom
  let V := F.mapTriangle.obj T
  let a := (derivedRationalPushforwardConstantIso e).symm
  let b := (derivedRationalPushforward j).mapIso (derivedRationalPushforwardConstantIso u).symm ≪≫
    square.symm.app (constantRationalComplex U)
  have hT : T ∈ distTriang _ := (openSupportSheafTriangle j).distinguished
  have hV : V ∈ distTriang _ := F.map_distinguished _ hT
  have hm : T.rotate.mor₁ ≫ b.hom = a.hom ≫ V.rotate.mor₁ := by
    change derivedConstantRestriction j ≫ ((derivedRationalPushforward j).map
        (derivedRationalPushforwardConstantIso u).inv ≫ square.inv.app (constantRationalComplex U)) =
      a.hom ≫ F.map (derivedConstantRestriction j)
    apply (cancel_mono (square.hom.app (constantRationalComplex U))).1
    let f := derivedConstantRestriction j
    let g := (derivedRationalPushforward j).map (derivedRationalPushforwardConstantIso u).inv
    let v := square.app (constantRationalComplex U)
    change (f ≫ g ≫ v.inv) ≫ v.hom = (a.hom ≫ F.map f) ≫ v.hom
    calc
      _ = f ≫ g ≫ (v.inv ≫ v.hom) := by simp only [Category.assoc]
      _ = f ≫ g := (congrArg (fun h => f ≫ g ≫ h) v.inv_hom_id).trans
        (congrArg (f ≫ ·) (Category.comp_id g))
      _ = a.hom ≫ F.map f ≫ v.hom := compactCubicSignRestriction_square.symm
      _ = _ := (Category.assoc _ _ _).symm
  exact (rotate _).preimageIso (isoTriangleOfIso₁₂ T.rotate V.rotate (rot_of_distTriang _ hT)
    (rot_of_distTriang _ hV) a b hm)

#print axioms compactCubicSupportSignTriangleIso

end

end MumfordUpstream.CubicSupportSignArrow
