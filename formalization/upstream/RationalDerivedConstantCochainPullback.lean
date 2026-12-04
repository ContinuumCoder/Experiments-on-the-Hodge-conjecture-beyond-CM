import MumfordUpstream.RationalOpenCochainPullback
import MumfordUpstream.RationalResolutionDerivedGlobal

/-! The map of actual injective cochain complexes represents the
canonical derived constant-sheaf restriction for arbitrary maps. -/

namespace MumfordUpstream.RationalDerivedConstantCochainPullback

open CategoryTheory HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open MumfordUpstream.RationalOpenCochainPullback MumfordUpstream.RationalResolutionDerivedGlobal
open MumfordUpstream.IntegerResolutionAugmentation
open OAI.Algebra.Homology.MapExtend.HomologicalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev S := RationalSheaves
private abbrev E := ComplexShape.embeddingUpNat
private abbrev A := constantRationalSheaf

local instance (X : TopCat.{0}) : HasDerivedCategory (S X) := HasDerivedCategory.standard _

variable {X Y : TopCat.{0}} (f : X ⟶ Y) (I : InjectiveResolution (A X)) (J : InjectiveResolution (A Y))

private abbrev P := rationalSheafPushforward f
private abbrev DP := derivedRationalPushforward f
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := S X)
local instance : (P f).Additive where map_add := rfl

private abbrev p := (P f).mapCochainComplexPlus
private abbrev u := (P f).rightDerivedFunctorPlusUnit
private abbrev F := CochainComplex.Plus.ι (S Y)
private abbrev L (X : TopCat.{0}) := CochainComplex.singleFunctor (S X) 0

private def pushSingle : (p f).obj (one (A X)) ≅ one ((P f).obj (A X)) :=
  (CochainComplex.Plus.fullyFaithfulι (S Y)).preimageIso
    ((singleMapHomologicalComplex (P f) (.up ℤ) 0).app (A X))

private def pushInteger : (p f).obj (injectiveResolutionPlus I) ≅
    (show CochainComplex.Plus (S Y) from
      ⟨(((P f).mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extend E,0,inferInstance⟩) :=
  (CochainComplex.Plus.fullyFaithfulι (S Y)).preimageIso (mapExtendCanonicalIso (P f) I.cocomplex E)

/-- The chosen cochain map, in integer degrees, has the original
pushforward model as its target. -/
def integerCochainPullback : injectiveResolutionPlus J ⟶ (p f).obj (injectiveResolutionPlus I) :=
  ⟨extendMap (injectiveCochainPullback f I J) E⟩ ≫ (pushInteger f I).inv

private abbrev unitCochain : one (A Y) ⟶ one ((P f).obj (A X)) :=
  ⟨(L Y).map (constantSheafRestriction f)⟩

private theorem integerCochainPullback_augmentation :
    intAug J ≫ integerCochainPullback f I J =
      unitCochain f ≫ (pushSingle f).inv ≫ (p f).map (intAug I) := by
  apply (cancel_mono (pushInteger f I).hom).mp
  apply (F (Y := Y)).map_injective
  apply HomologicalComplex.Hom.ext
  funext n
  by_cases hn : n = 0
  · subst n
    let T := P f
    let K := (T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
    let d := injectiveCochainPullback f I J
    let a := constantSheafRestriction f
    let i := I.cocomplex.extendXIso E (i := 0) rfl
    let j := J.cocomplex.extendXIso E (i := 0) rfl
    let k := K.extendXIso E (i := 0) rfl
    let x := singleObjXSelf (.up ℤ) 0 (A X)
    let y := singleObjXSelf (.up ℤ) 0 (A Y)
    let z := singleObjXSelf (.up ℤ) 0 (T.obj (A X))
    let s := (singleMapHomologicalComplex T (.up ℤ) 0).app (A X)
    let e := mapExtendCanonicalIso T I.cocomplex E
    have hI : (intAugmentation I).f 0 = x.hom ≫ I.ι.f 0 ≫ i.inv := by
      simp only [intAugmentation,comp_f,extendSingleIso_inv_f,extendMap_f _ _ (show E.f 0 = 0 from rfl),
        Category.assoc,Iso.inv_hom_id_assoc]
      rfl
    have hJ : (intAugmentation J).f 0 = y.hom ≫ J.ι.f 0 ≫ j.inv := by
      simp only [intAugmentation,comp_f,extendSingleIso_inv_f,extendMap_f _ _ (show E.f 0 = 0 from rfl),
        Category.assoc,Iso.inv_hom_id_assoc]
      rfl
    have hF := mapExtendCanonicalIso_hom_f T I.cocomplex E (show E.f 0 = 0 from rfl)
    have hS : s.inv.f 0 = z.hom ≫ T.map x.inv :=
      singleMapHomologicalComplex_inv_app_self T (.up ℤ) 0 (A X)
    have hmap : (extendMap d E).f 0 = j.hom ≫ d.f 0 ≫ k.inv :=
      extendMap_f d E (show E.f 0 = 0 from rfl)
    have hconst : ((L Y).map a).f 0 = y.hom ≫ a ≫ z.inv := by
      exact (single_map_f_self (.up ℤ) 0 a)
    simp only [integerCochainPullback,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    simp only [Functor.map_comp,comp_f]
    have hPush : (F (Y := Y)).map (pushSingle f).inv = s.inv :=
      (CochainComplex.Plus.fullyFaithfulι (S Y)).map_preimage _
    have hIntP : (F (Y := Y)).map (pushInteger f I).hom = e.hom :=
      (CochainComplex.Plus.fullyFaithfulι (S Y)).map_preimage _
    rw [hPush,hIntP]
    change (intAugmentation J).f 0 ≫ (extendMap d E).f 0 =
      ((L Y).map a).f 0 ≫ s.inv.f 0 ≫ T.map ((intAugmentation I).f 0) ≫ e.hom.f 0
    rw [hI,hJ,hF,hS,hmap,hconst]
    simp only [Functor.map_comp,Category.assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id]
    rw [← Category.assoc (T.map i.inv),← T.map_comp,i.inv_hom_id,T.map_id,Category.id_comp]
    rw [← Category.assoc (T.map x.inv),← T.map_comp,x.inv_hom_id,T.map_id,Category.id_comp]
    rw [reassoc_of% (injectiveCochainPullback_augmentation f I J)]
  · exact (isZero_single_obj_X (.up ℤ) 0 (A Y) n hn).eq_of_src _ _

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 400000 in
/-- The choice of cochain extension represents precisely the canonical
derived map obtained from restriction of the constant sheaf. -/
theorem derivedConstantRestriction_model :
    (Q Y).map (integerCochainPullback f I J) ≫ (u f).app (injectiveResolutionPlus I) ≫
      (DP f).map (injectiveResolutionToSingle I).hom =
    (injectiveResolutionToSingle J).hom ≫ derivedConstantRestriction f := by
  let E := (Q Y).obj (one (A Y))
  let K := (Q Y).obj (injectiveResolutionPlus J)
  let a : E ⟶ K := (Q Y).map (intAug J)
  let b : E ≅ K := @asIso _ _ _ _ a (injectiveResolutionAug_isIso J)
  let Z := (DP f).obj ((DerivedCategory.Plus.singleFunctor (S X) 0).obj (A X))
  let q : (DerivedCategory.Plus.singleFunctor (S Y) 0).obj (A Y) ⟶ Z := derivedConstantRestriction f
  let LHS : K ⟶ Z := (Q Y).map (integerCochainPullback f I J) ≫ (u f).app (injectiveResolutionPlus I) ≫
    (DP f).map (injectiveResolutionToSingle I).hom
  let RHS : K ⟶ Z := (injectiveResolutionToSingle J).hom ≫ q
  change LHS = RHS
  suffices h : a ≫ LHS = a ≫ RHS by
    have h := congrArg (b.inv ≫ ·) h
    change b.inv ≫ b.hom ≫ LHS = b.inv ≫ b.hom ≫ RHS at h
    simpa only [b.inv_hom_id_assoc] using h
  dsimp only [a, LHS, RHS]
  rw [reassoc_of% (injectiveResolutionToSingle_augmentation J)]
  rw [← (Q Y).map_comp_assoc,integerCochainPullback_augmentation]
  simp only [Functor.map_comp,Category.assoc]
  have hN := (u f).naturality (intAug I)
  change (Q Y).map (unitCochain f) ≫ (Q Y).map (pushSingle f).inv ≫
    (Q Y).map ((p f).map (intAug I)) ≫ (u f).app (injectiveResolutionPlus I) ≫
    (DP f).map (injectiveResolutionToSingle I).hom = _
  rw [reassoc_of% hN, ← (DP f).map_comp, injectiveResolutionToSingle_augmentation]
  let q₀ : E ⟶ (DP f).obj ((Q X).obj (one (A X))) := q
  change (Q Y).map (unitCochain f) ≫ (Q Y).map (pushSingle f).inv ≫
    (u f).app (one (A X)) ≫ (DP f).map (𝟙 ((Q X).obj (one (A X)))) = 𝟙 E ≫ q₀
  rw [(DP f).map_id]
  let unit : (Q Y).obj ((p f).obj (one (A X))) ⟶ (DP f).obj ((Q X).obj (one (A X))) :=
    (u f).app (one (A X))
  change (Q Y).map (unitCochain f) ≫ (Q Y).map (pushSingle f).inv ≫
    unit ≫ 𝟙 ((DP f).obj ((Q X).obj (one (A X)))) = 𝟙 E ≫ q₀
  rw [Category.comp_id, Category.id_comp]
  have hS : (Q Y).map (unitCochain f) =
      (DerivedCategory.Plus.singleFunctor (S Y) 0).map (constantSheafRestriction f) := by
    apply (DerivedCategory.Plus.ι (C := S Y)).map_injective
    let F := DerivedCategory.Plus.ι (C := S Y)
    let a := constantSheafRestriction f
    let c := (DerivedCategory.Plus.singleFunctorιIso (S Y) 0).symm
    let d := (DerivedCategory.singleFunctorIsoCompQ (S Y) 0).symm
    have hc : d.hom.app (A Y) ≫ c.hom.app (A Y) = 𝟙 _ := by rfl
    have hc' : d.hom.app ((P f).obj (A X)) ≫ c.hom.app ((P f).obj (A X)) = 𝟙 _ := by rfl
    have hNat : F.map ((Q Y).map (unitCochain f)) ≫
        (d.hom.app ((P f).obj (A X)) ≫ c.hom.app ((P f).obj (A X))) =
      (d.hom.app (A Y) ≫ c.hom.app (A Y)) ≫ F.map ((DerivedCategory.Plus.singleFunctor (S Y) 0).map a) := by
      change DerivedCategory.Q.map ((L Y).map a) ≫
        (d.hom.app ((P f).obj (A X)) ≫ c.hom.app ((P f).obj (A X))) =
        (d.hom.app (A Y) ≫ c.hom.app (A Y)) ≫ ((DerivedCategory.Plus.singleFunctor (S Y) 0) ⋙ F).map a
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ c.hom.app ((P f).obj (A X))) (d.hom.naturality a)).trans
        ((Category.assoc _ _ _).trans
        ((congrArg (d.hom.app (A Y) ≫ ·) (c.hom.naturality a)).trans (Category.assoc _ _ _).symm)))
    rw [hc,hc'] at hNat
    exact (Category.comp_id _).symm.trans (hNat.trans (Category.id_comp _))
  rw [hS]
  rfl

#print axioms derivedConstantRestriction_model

end
end MumfordUpstream.RationalDerivedConstantCochainPullback
