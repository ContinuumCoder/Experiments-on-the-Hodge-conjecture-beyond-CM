import MumfordUpstream.AdditiveGlobalDeck
import MumfordUpstream.OpenPushforwardGlobalReadout
import MumfordUpstream.DerivedPushforwardCoefficient
import MumfordUpstream.ZariskiLowDegreeLeray

/-! # Derived global sections on a rectangle of continuous maps -/

namespace MumfordUpstream.AdditiveOpenGlobalRectangle

open CategoryTheory Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.DerivedPushforwardCoefficient MumfordUpstream.ZariskiLowDegreeLeray
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private abbrev Coeff := AddCommGrpCat.{0}
private abbrev AdditiveSheaves (X : TopCat.{0}) := X.Sheaf Coeff
private abbrev additivePushforward {U X : TopCat.{0}} (f : U ⟶ X) := TopCat.Sheaf.pushforward Coeff f
private abbrev additiveSections (X : TopCat.{0}) :=
  FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X

local instance (X : TopCat.{0}) : HasDerivedCategory (AdditiveSheaves X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Coeff := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (additiveSections X).Additive := ⟨by intros; rfl⟩
local instance {X Y : TopCat.{0}} (f : X ⟶ Y) : (additivePushforward f).Additive where
  map_add := by intros; rfl
local instance {X Y : TopCat.{0}} (f : X ⟶ Y) : (additivePushforward f).PreservesInjectiveObjects :=
  sheafPushforward_preservesInjectiveObjects f

private abbrev Γ := additiveSections
private abbrev ΓD (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlus
private abbrev P := @additivePushforward
private abbrev R {U X : TopCat.{0}} (f : U ⟶ X) := (P f).rightDerivedFunctorPlus
private abbrev C (X : TopCat.{0}) := CochainComplex.Plus (AdditiveSheaves X)
private abbrev D (X : TopCat.{0}) := DerivedCategory.Plus (AdditiveSheaves X)
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := AdditiveSheaves X)
private abbrev QM := DerivedCategory.Plus.Q (C := Coeff)
private abbrev pc {X Y : TopCat.{0}} (f : X ⟶ Y) := (P f).mapCochainComplexPlus
private abbrev β {X Y : TopCat.{0}} (f : X ⟶ Y) := (P f).rightDerivedFunctorPlusUnit
private abbrev γ (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlusUnit
private def additiveSections_pushforwardIso {X Y : TopCat.{0}} (f : X ⟶ Y) :
    P f ⋙ Γ Y ≅ Γ X := Iso.refl _

/-- Derived global sections computed on the source of the continuous map. -/
def additiveDerivedSections_pushforwardIso {X Y : TopCat.{0}} (f : X ⟶ Y) :
    R f ⋙ ΓD Y ≅ ΓD X :=
  (rightDerivedCompositionIsoOfPreservesInjectives (P f) (Γ Y)).symm

private abbrev θ {X Y : TopCat.{0}} (f : X ⟶ Y) := additiveDerivedSections_pushforwardIso f
private abbrev α {X Y : TopCat.{0}} (f : X ⟶ Y) :=
  mapCochainComplexPlusCompNatIso (P f) (Γ Y) (additiveSections_pushforwardIso f)

private theorem unit_after_injective_pushforward {X Y : TopCat.{0}} (f : X ⟶ Y)
    {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A] (G : AdditiveSheaves Y ⥤ A) [G.Additive]
    (L : CochainComplex.Plus (InjectiveObject (AdditiveSheaves X))) :
    IsIso (G.rightDerivedFunctorPlusUnit.app
      ((pc f).obj ((InjectiveObject.ι (AdditiveSheaves X)).mapCochainComplexPlus.obj L))) := by
  have (n : ℤ) : Injective (((pc f).obj ((InjectiveObject.ι (AdditiveSheaves X)).mapCochainComplexPlus.obj L)).obj.X n) := by
    change Injective ((P f).obj (L.obj.X n).obj)
    infer_instance
  exact isIso_rightDerivedUnit_of_injective G _

theorem additiveDerivedSections_pushforwardIso_unit {X Y : TopCat.{0}} (f : X ⟶ Y) (K : C X) :
    (γ Y).app ((pc f).obj K) ≫ (ΓD Y).map ((β f).app K) ≫ (θ f).hom.app ((Q X).obj K) =
      QM.map ((α f).hom.app K) ≫ (γ X).app K := by
  let e := rightDerivedCompositionIsoOfPreservesInjectives (P f) (Γ Y)
  let a := (e.app ((Q X).obj K)).hom
  let b := (e.app ((Q X).obj K)).inv
  have hz : (α f).hom.app K = 𝟙 _ := by
    apply (CochainComplex.Plus.ι Coeff).map_injective
    apply HomologicalComplex.Hom.ext
    funext n
    change ((α f).hom.app K).hom.f n = 𝟙 _
    rw [mapCochainComplexPlusCompNatIso_hom_f]
    rfl
  have h := rightDerivedCompositionOfPreservesInjectives_unit_app (P f) (Γ Y) K
  calc
    _ = ((γ X).app K ≫ a) ≫ b := (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ b) h.symm)
    _ = _ := by
      let v := ((Γ X).rightDerivedFunctorPlusUnit.app K)
      have hc : a ≫ b = 𝟙 ((ΓD X).obj ((Q X).obj K)) := (e.app _).hom_inv_id
      have hd : v ≫ a ≫ b = v := (congrArg (v ≫ ·) hc).trans (Category.comp_id v)
      have he : QM.map ((α f).hom.app K) ≫ v = v := by
        rw [hz, QM.map_id, Category.id_comp]
      exact (Category.assoc v a b).trans (hd.trans he.symm)

variable {U X V B : TopCat.{0}} (i : U ⟶ X) (j : V ⟶ B) (g : U ⟶ V) (f : X ⟶ B)
  (h : i ≫ f = g ≫ j)

private def η : P i ⋙ P f ≅ P g ⋙ P j :=
  eqToIso (congrArg (P (U := U) (X := B)) h)
private abbrev cochainRectangle := mapCochainComplexPlusCompNatIso (P i) (P f) (η i j g f h)

/-- The canonical additive right-derived comparison for any commutative
topological rectangle. Each direct image carries injectives to injectives. -/
def additiveDerivedDirectImageRectangleIso : R i ⋙ R f ≅ R g ⋙ R j :=
  (rightDerivedCompositionIsoOfPreservesInjectives (P i) (P f)).symm ≪≫
    rightDerivedNatIso (η i j g f h) ≪≫ rightDerivedCompositionIsoOfPreservesInjectives (P g) (P j)

/-- Actual unit normalization of the derived rectangular comparison. -/
theorem additiveDerivedDirectImageRectangleIso_unit (K : C U) :
    (β f).app ((pc i).obj K) ≫ (R f).map ((β i).app K) ≫
      (additiveDerivedDirectImageRectangleIso i j g f h).hom.app ((Q U).obj K) =
    (Q B).map ((cochainRectangle i j g f h).hom.app K) ≫ (β j).app ((pc g).obj K) ≫ (R j).map ((β g).app K) := by
  let c := (rightDerivedCompositionIsoOfPreservesInjectives (P i) (P f)).symm ≪≫ rightDerivedNatIso (η i j g f h)
  let d := rightDerivedCompositionIsoOfPreservesInjectives (P g) (P j)
  have hc := rightDerivedCompNatIso_normalized (P i) (P f) (η i j g f h)
    (unit_after_injective_pushforward i (P f)) K
  have hd := rightDerivedCompositionOfPreservesInjectives_unit_app (P g) (P j) K
  have hcomp : (additiveDerivedDirectImageRectangleIso i j g f h).hom.app ((Q U).obj K) =
      c.hom.app ((Q U).obj K) ≫ d.hom.app ((Q U).obj K) := by
    simp only [additiveDerivedDirectImageRectangleIso, c, d, Iso.trans_hom, NatTrans.comp_app, Category.assoc]
  rw [hcomp]
  calc
    _ = ((β f).app ((pc i).obj K) ≫ (R f).map ((β i).app K) ≫ c.hom.app ((Q U).obj K)) ≫
        d.hom.app ((Q U).obj K) := by simp only [Category.assoc]
    _ = ((Q B).map ((cochainRectangle i j g f h).hom.app K) ≫
        ((P g ⋙ P j).rightDerivedFunctorPlusUnit.app K)) ≫ d.hom.app ((Q U).obj K) := congrArg (· ≫ _) hc
    _ = _ := by rw [Category.assoc, hd]

private theorem underivedGlobalRectangle (F : AdditiveSheaves U) :
    (additiveSections_pushforwardIso f).hom.app ((P i).obj F) ≫
        (additiveSections_pushforwardIso i).hom.app F =
      (Γ B).map ((η i j g f h).hom.app F) ≫
        (additiveSections_pushforwardIso j).hom.app ((P g).obj F) ≫
        (additiveSections_pushforwardIso g).hom.app F := by
  let obj (a : U ⟶ B) := (P a).obj F
  have he : ∀ (a b : U ⟶ B) (p : a = b),
      (Γ B).map ((eqToIso (congrArg (P (U := U) (X := B)) p)).hom.app F) =
        𝟙 ((Γ U).obj F) := by
    intro a b p
    subst b
    exact (Γ B).map_id (obj a)
  change 𝟙 _ ≫ 𝟙 _ = (Γ B).map ((η i j g f h).hom.app F) ≫ 𝟙 _ ≫ 𝟙 _
  rw [show (Γ B).map ((η i j g f h).hom.app F) = 𝟙 _ from he _ _ h]
  simp only [Category.id_comp]
  rfl

private theorem cochainGlobalRectangle (K : C U) :
    (α f).hom.app ((pc i).obj K) ≫ (α i).hom.app K =
      (Γ B).mapCochainComplexPlus.map ((cochainRectangle i j g f h).hom.app K) ≫
        (α j).hom.app ((pc g).obj K) ≫ (α g).hom.app K := by
  apply (CochainComplex.Plus.ι Coeff).map_injective
  apply HomologicalComplex.Hom.ext
  funext n
  change ((α f).hom.app ((pc i).obj K)).hom.f n ≫ ((α i).hom.app K).hom.f n =
    (Γ B).map (((cochainRectangle i j g f h).hom.app K).hom.f n) ≫
      ((α j).hom.app ((pc g).obj K)).hom.f n ≫ ((α g).hom.app K).hom.f n
  simp only [mapCochainComplexPlusCompNatIso_hom_f]
  exact underivedGlobalRectangle i j g f h (K.obj.X n)

private theorem globalRectangle_atInjective (K : C U) [∀ n, Injective (K.obj.X n)] :
    (θ f).hom.app ((R i).obj ((Q U).obj K)) ≫ (θ i).hom.app ((Q U).obj K) =
      (ΓD B).map ((additiveDerivedDirectImageRectangleIso i j g f h).hom.app ((Q U).obj K)) ≫
        (θ j).hom.app ((R g).obj ((Q U).obj K)) ≫ (θ g).hom.app ((Q U).obj K) := by
  let S := ΓD B
  let L := (pc i).obj K
  let N := (pc g).obj K
  let W := (pc f).obj L
  let T := (pc j).obj N
  let D₀ := (Q U).obj K
  let a := (β i).app K
  let b := (β f).app L
  let c := (β g).app K
  let d := (β j).app N
  let z := (cochainRectangle i j g f h).hom.app K
  let r := (additiveDerivedDirectImageRectangleIso i j g f h).hom.app D₀
  have (n : ℤ) : Injective (L.obj.X n) := by change Injective ((P i).obj (K.obj.X n)); infer_instance
  have (n : ℤ) : Injective (W.obj.X n) := by change Injective ((P f).obj (L.obj.X n)); infer_instance
  let : IsIso a := isIso_rightDerivedUnit_of_injective (P i) K
  let : IsIso b := isIso_rightDerivedUnit_of_injective (P f) L
  let : IsIso ((γ B).app W) := isIso_rightDerivedUnit_of_injective (Γ B) W
  let u := (γ B).app W ≫ S.map b ≫ S.map ((R f).map a)
  have hr : b ≫ (R f).map a ≫ r = (Q B).map z ≫ d ≫ (R j).map c :=
    additiveDerivedDirectImageRectangleIso_unit i j g f h K
  have ha : S.map ((R f).map a) ≫ (θ f).hom.app ((R i).obj D₀) =
      (θ f).hom.app ((Q X).obj L) ≫ (ΓD X).map a := (θ f).hom.naturality a
  have hc : S.map ((R j).map c) ≫ (θ j).hom.app ((R g).obj D₀) =
      (θ j).hom.app ((Q V).obj N) ≫ (ΓD V).map c := (θ j).hom.naturality c
  have hv : (γ B).app W ≫ S.map ((Q B).map z) =
      QM.map ((Γ B).mapCochainComplexPlus.map z) ≫ (γ B).app T := ((γ B).naturality z).symm
  have h₁ : u ≫ (θ f).hom.app ((R i).obj D₀) ≫ (θ i).hom.app D₀ =
      QM.map ((α f).hom.app L ≫ (α i).hom.app K) ≫ (γ U).app K := by
    dsimp only [u]
    calc
      _ = ((γ B).app W ≫ S.map b ≫ (θ f).hom.app ((Q X).obj L)) ≫
          (ΓD X).map a ≫ (θ i).hom.app D₀ := by
        simpa only [Category.assoc] using congrArg
          (fun v => (γ B).app W ≫ S.map b ≫ v ≫ (θ i).hom.app D₀) ha
      _ = QM.map ((α f).hom.app L) ≫ (γ X).app L ≫ (ΓD X).map a ≫ (θ i).hom.app D₀ := by
        rw [additiveDerivedSections_pushforwardIso_unit]; simp only [Category.assoc]
      _ = _ := by rw [QM.map_comp, Category.assoc, additiveDerivedSections_pushforwardIso_unit]
  have h₂ : u ≫ S.map r ≫ (θ j).hom.app ((R g).obj D₀) ≫ (θ g).hom.app D₀ =
      QM.map ((Γ B).mapCochainComplexPlus.map z ≫ (α j).hom.app N ≫ (α g).hom.app K) ≫ (γ U).app K := by
    dsimp only [u]
    calc
      _ = (γ B).app W ≫ S.map (b ≫ (R f).map a ≫ r) ≫
          (θ j).hom.app ((R g).obj D₀) ≫ (θ g).hom.app D₀ := by simp only [S.map_comp, Category.assoc]
      _ = ((γ B).app W ≫ S.map ((Q B).map z)) ≫ S.map d ≫
          (S.map ((R j).map c) ≫ (θ j).hom.app ((R g).obj D₀)) ≫ (θ g).hom.app D₀ := by
        rw [hr]; simp only [S.map_comp, Category.assoc]
      _ = QM.map ((Γ B).mapCochainComplexPlus.map z) ≫
          ((γ B).app T ≫ S.map d ≫ (θ j).hom.app ((Q V).obj N)) ≫ (ΓD V).map c ≫ (θ g).hom.app D₀ := by
        rw [hv, hc]; simp only [Category.assoc]
      _ = QM.map ((Γ B).mapCochainComplexPlus.map z) ≫ QM.map ((α j).hom.app N) ≫
          ((γ V).app N ≫ (ΓD V).map c ≫ (θ g).hom.app D₀) := by
        rw [additiveDerivedSections_pushforwardIso_unit]; simp only [Category.assoc]
      _ = _ := by rw [additiveDerivedSections_pushforwardIso_unit]; simp only [QM.map_comp, Category.assoc]
  let : Epi u := by dsimp only [u]; infer_instance
  apply (cancel_epi u).mp
  change u ≫ (θ f).hom.app ((R i).obj D₀) ≫ (θ i).hom.app D₀ =
    u ≫ S.map r ≫ (θ j).hom.app ((R g).obj D₀) ≫ (θ g).hom.app D₀
  rw [h₁, h₂, cochainGlobalRectangle i j g f h K]

/-- The native sections comparisons commute around the actual rectangle. -/
theorem additiveDerivedSections_pushforwardIso_rectangle (A : D U) :
    (θ f).hom.app ((R i).obj A) ≫ (θ i).hom.app A =
      (ΓD B).map ((additiveDerivedDirectImageRectangleIso i j g f h).hom.app A) ≫
        (θ j).hom.app ((R g).obj A) ≫ (θ g).hom.app A := by
  let J := (InjectiveObject.ι (AdditiveSheaves U)).mapCochainComplexPlus
  have : (J ⋙ Q U).EssSurj := (CochainComplex.Plus.localizerMorphism (AdditiveSheaves U)).essSurj_of_hasRightResolutions (Q U)
  let K := (J ⋙ Q U).objPreimage A
  let e := (J ⋙ Q U).objObjPreimageIso A
  let l : (R i ⋙ R f) ⋙ ΓD B ⟶ ΓD U := (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (R i) (θ f).hom ≫ (θ i).hom
  let r : (R i ⋙ R f) ⋙ ΓD B ⟶ ΓD U := Functor.whiskerRight (additiveDerivedDirectImageRectangleIso i j g f h).hom _ ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (R g) (θ j).hom ≫ (θ g).hom
  have hl (A' : D U) : l.app A' = (θ f).hom.app ((R i).obj A') ≫ (θ i).hom.app A' := by
    change 𝟙 _ ≫ _ = _
    exact Category.id_comp _
  have hr (A' : D U) : r.app A' = (ΓD B).map ((additiveDerivedDirectImageRectangleIso i j g f h).hom.app A') ≫
      (θ j).hom.app ((R g).obj A') ≫ (θ g).hom.app A' := by
    simp only [r, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, Category.id_comp]
  have hK : l.app ((J ⋙ Q U).obj K) = r.app ((J ⋙ Q U).obj K) := by
    have (n : ℤ) : Injective ((J.obj K).obj.X n) := (K.obj.X n).property
    rw [hl, hr]
    exact globalRectangle_atInjective i j g f h (J.obj K)
  have hA : l.app A = r.app A := by
    let F := (R i ⋙ R f) ⋙ ΓD B
    apply (cancel_epi (F.mapIso e).hom).mp
    exact (l.naturality e.hom).trans ((congrArg (· ≫ (ΓD U).map e.hom) hK).trans (r.naturality e.hom).symm)
  exact (hl A).symm.trans (hA.trans (hr A))

#print axioms additiveDerivedDirectImageRectangleIso_unit
#print axioms additiveDerivedSections_pushforwardIso_rectangle

end

end MumfordUpstream.AdditiveOpenGlobalRectangle
