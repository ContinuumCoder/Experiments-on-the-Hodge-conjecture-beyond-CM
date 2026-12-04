import MumfordUpstream.RationalResolutionDerivedGlobal
import MumfordUpstream.RationalInjectiveHomeomorphism
import OAI.Algebra.Homology.MapExtend

/-! Extending an injective resolution to integer degrees commutes with
pushforward along a homeomorphism, including the ordinary augmentation. -/

namespace MumfordUpstream.RationalPushResolutionPlus

open CategoryTheory HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.IntegerResolutionAugmentation
open MumfordUpstream.RationalInjectiveHomeomorphism MumfordUpstream.RationalResolutionDerivedGlobal
open OAI.Algebra.Homology.MapExtend.HomologicalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev P {X Y : TopCat.{0}} (e : X ≅ Y) := rationalSheafPushforward e.hom
private abbrev S := RationalSheaves
private abbrev E := ComplexShape.embeddingUpNat

local instance {X Y : TopCat.{0}} (e : X ≅ Y) : (P e).Additive where
  map_add := rfl

private abbrev one {X : TopCat.{0}} (A : S X) : CochainComplex.Plus (S X) :=
  ⟨(CochainComplex.singleFunctor (S X) 0).obj A, 0, inferInstance⟩

private abbrev aug {X : TopCat.{0}} {A : S X} (I : InjectiveResolution A) : one A ⟶ injectiveResolutionPlus I :=
  ⟨intAugmentation I⟩

variable {X Y : TopCat.{0}} (e : X ≅ Y) {A : S X} (I : InjectiveResolution A)

def pushResolutionPlusIso : (P e).mapCochainComplexPlus.obj (injectiveResolutionPlus I) ≅
    injectiveResolutionPlus (pushforwardInjectiveResolution e I) :=
  (CochainComplex.Plus.fullyFaithfulι (S Y)).preimageIso (mapExtendCanonicalIso (P e) I.cocomplex E)

def pushSinglePlusIso : (P e).mapCochainComplexPlus.obj (one A) ≅ one ((P e).obj A) :=
  (CochainComplex.Plus.fullyFaithfulι (S Y)).preimageIso ((singleMapHomologicalComplex (P e) (.up ℤ) 0).app A)

theorem pushResolutionPlusIso_augmentation : (P e).mapCochainComplexPlus.map (aug I) ≫ (pushResolutionPlusIso e I).hom =
    (pushSinglePlusIso e (A := A)).hom ≫ aug (pushforwardInjectiveResolution e I) := by
  apply (CochainComplex.Plus.ι (S Y)).map_injective
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i = 0
  · subst i
    let F := P e
    let p := (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
    let C := mapExtendCanonicalIso F I.cocomplex E
    let v := (singleMapHomologicalComplex F (.up ℤ) 0).app A
    change F.map ((intAugmentation I).f 0) ≫ C.hom.f 0 =
      v.hom.f 0 ≫ (intAugmentation (pushforwardInjectiveResolution e I)).f 0
    let z := singleObjXSelf (.up ℤ) 0 A
    let z' := singleObjXSelf (.up ℤ) 0 (F.obj A)
    let n := singleObjXSelf (.up ℕ) 0 A
    let n' := singleObjXSelf (.up ℕ) 0 (F.obj A)
    let pX := I.cocomplex.extendXIso E (i := 0) rfl
    let pY := p.extendXIso E (i := 0) rfl
    have h₁ : (intAugmentation I).f 0 = z.hom ≫ n.inv ≫ I.ι.f 0 ≫ pX.inv := by
      simp only [intAugmentation, comp_f, extendSingleIso_inv_f, extendMap_f _ _ (show E.f 0 = 0 from rfl),
        Category.assoc, Iso.inv_hom_id_assoc]
      rfl
    have h₂ : (intAugmentation (pushforwardInjectiveResolution e I)).f 0 =
        z'.hom ≫ n'.inv ≫ F.map (I.ι.f 0) ≫ pY.inv := by
      simp only [intAugmentation, comp_f, extendSingleIso_inv_f, extendMap_f _ _ (show E.f 0 = 0 from rfl),
        Category.assoc, Iso.inv_hom_id_assoc]
      rw [pushforwardInjectiveResolution_aug_zero]
      rfl
    have hv : v.hom.f 0 = F.map z.hom ≫ z'.inv := singleMapHomologicalComplex_hom_app_self F (.up ℤ) 0 A
    have hn : F.map n.inv = n'.inv := by
      change F.map (𝟙 A) = 𝟙 (F.obj A)
      exact F.map_id A
    have hC : C.hom.f 0 = F.map pX.hom ≫ pY.inv := mapExtendCanonicalIso_hom_f F I.cocomplex E (show E.f 0 = 0 from rfl)
    rw [h₁, h₂, hv, hC]
    simp only [F.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (F.map pX.inv), ← F.map_comp, pX.inv_hom_id, F.map_id, Category.id_comp, hn]
  · exact ((P e).map_isZero (isZero_single_obj_X (.up ℤ) 0 A i hi)).eq_of_src _ _

#print axioms pushResolutionPlusIso_augmentation

end
end MumfordUpstream.RationalPushResolutionPlus
