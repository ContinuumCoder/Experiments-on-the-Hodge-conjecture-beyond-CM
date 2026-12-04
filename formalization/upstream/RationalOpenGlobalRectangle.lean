import MumfordUpstream.RationalConstantRectangle
import Mumford.CurveDerivedPushforward

/-! # Derived global sections on a rectangle of continuous maps -/

namespace MumfordUpstream.RationalOpenGlobalRectangle

open CategoryTheory Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open MumfordUpstream.RationalConstantRectangle

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private abbrev Coeff := ModuleCat.{0} ℚ

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Coeff := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (rationalGlobalSections X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Coeff).isRightAdjoint
local instance (X : TopCat.{0}) : (rationalGlobalSections X).Additive := Functor.additive_of_preserves_binary_products _
local instance {X Y : TopCat.{0}} (f : X ⟶ Y) : (rationalSheafPushforward f).Additive where
  map_add := by intros; rfl
local instance {X Y : TopCat.{0}} (f : X ⟶ Y) : (rationalSheafPushforward f).PreservesInjectiveObjects :=
  rationalPushforward_preservesInjectives f

private abbrev Γ := rationalGlobalSections
private abbrev ΓD := derivedRationalGlobalSections
private abbrev P := @rationalSheafPushforward
private abbrev R := @derivedRationalPushforward
private abbrev C (X : TopCat.{0}) := CochainComplex.Plus (RationalSheaves X)
private abbrev D (X : TopCat.{0}) := DerivedCategory.Plus (RationalSheaves X)
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := RationalSheaves X)
private abbrev QM := DerivedCategory.Plus.Q (C := Coeff)
private abbrev pc {X Y : TopCat.{0}} (f : X ⟶ Y) := (P f).mapCochainComplexPlus
private abbrev β {X Y : TopCat.{0}} (f : X ⟶ Y) := (P f).rightDerivedFunctorPlusUnit
private abbrev γ (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlusUnit
private abbrev θ {X Y : TopCat.{0}} (f : X ⟶ Y) := derivedSections_pushforwardIso f
private abbrev α {X Y : TopCat.{0}} (f : X ⟶ Y) :=
  mapCochainComplexPlusCompNatIso (P f) (Γ Y) (rationalGlobalSections_pushforwardIso f)

private theorem unit_after_injective_pushforward {X Y : TopCat.{0}} (f : X ⟶ Y)
    {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A] (G : RationalSheaves Y ⥤ A) [G.Additive]
    (L : CochainComplex.Plus (InjectiveObject (RationalSheaves X))) :
    IsIso (G.rightDerivedFunctorPlusUnit.app
      ((pc f).obj ((InjectiveObject.ι (RationalSheaves X)).mapCochainComplexPlus.obj L))) := by
  have (n : ℤ) : Injective (((pc f).obj ((InjectiveObject.ι (RationalSheaves X)).mapCochainComplexPlus.obj L)).obj.X n) := by
    change Injective ((P f).obj (L.obj.X n).obj)
    infer_instance
  exact isIso_rightDerivedUnit_of_injective G _

/-- The whole-space comparison on a cochain complex is normalized by the
two genuine units for direct image and sections. -/
theorem derivedSections_pushforwardIso_unit {X Y : TopCat.{0}} (f : X ⟶ Y) (K : C X) :
    (γ Y).app ((pc f).obj K) ≫ (ΓD Y).map ((β f).app K) ≫ (θ f).hom.app ((Q X).obj K) =
      QM.map ((α f).hom.app K) ≫ (γ X).app K :=
  rightDerivedCompNatIso_normalized (P f) (Γ Y) (rationalGlobalSections_pushforwardIso f)
    (unit_after_injective_pushforward f (Γ Y)) K

variable {U X V B : TopCat.{0}} (i : U ⟶ X) (j : V ⟶ B) (g : U ⟶ V) (f : X ⟶ B)
  (h : i ≫ f = g ≫ j)

private abbrev η := rationalPushforwardRectangleIso i j g f h
private abbrev cochainRectangle := mapCochainComplexPlusCompNatIso (P i) (P f) (η i j g f h)

/-- The canonical right-derived comparison for any commutative topological
rectangle. Each direct image carries injectives to injectives. -/
def derivedDirectImageRectangleIso : R i ⋙ R f ≅ R g ⋙ R j :=
  (rightDerivedCompositionIsoOfPreservesInjectives (P i) (P f)).symm ≪≫
    rightDerivedNatIso (η i j g f h) ≪≫ rightDerivedCompositionIsoOfPreservesInjectives (P g) (P j)

/-- Actual unit normalization of the derived rectangular comparison. -/
theorem derivedDirectImageRectangleIso_unit (K : C U) :
    (β f).app ((pc i).obj K) ≫ (R f).map ((β i).app K) ≫
      (derivedDirectImageRectangleIso i j g f h).hom.app ((Q U).obj K) =
    (Q B).map ((cochainRectangle i j g f h).hom.app K) ≫ (β j).app ((pc g).obj K) ≫ (R j).map ((β g).app K) := by
  let c := (rightDerivedCompositionIsoOfPreservesInjectives (P i) (P f)).symm ≪≫ rightDerivedNatIso (η i j g f h)
  let d := rightDerivedCompositionIsoOfPreservesInjectives (P g) (P j)
  have hc := rightDerivedCompNatIso_normalized (P i) (P f) (η i j g f h)
    (unit_after_injective_pushforward i (P f)) K
  have hd := rightDerivedCompositionOfPreservesInjectives_unit_app (P g) (P j) K
  have hcomp : (derivedDirectImageRectangleIso i j g f h).hom.app ((Q U).obj K) =
      c.hom.app ((Q U).obj K) ≫ d.hom.app ((Q U).obj K) := by
    simp only [derivedDirectImageRectangleIso, c, d, Iso.trans_hom, NatTrans.comp_app, Category.assoc]
  rw [hcomp]
  calc
    _ = ((β f).app ((pc i).obj K) ≫ (R f).map ((β i).app K) ≫ c.hom.app ((Q U).obj K)) ≫
        d.hom.app ((Q U).obj K) := by simp only [Category.assoc]
    _ = ((Q B).map ((cochainRectangle i j g f h).hom.app K) ≫
        ((P g ⋙ P j).rightDerivedFunctorPlusUnit.app K)) ≫ d.hom.app ((Q U).obj K) := congrArg (· ≫ _) hc
    _ = _ := by rw [Category.assoc, hd]

private theorem equalPushforward_comp_sections {A T : TopCat.{0}} {a b : A ⟶ T}
    (e : a = b) (F : RationalSheaves A) : (rationalGlobalSections_pushforwardIso a).hom.app F =
      (Γ T).map ((eqToIso (congrArg rationalSheafPushforward e)).hom.app F) ≫
        (rationalGlobalSections_pushforwardIso b).hom.app F := by
  subst b
  change _ = (Γ T).map (𝟙 _) ≫ _
  rw [(Γ T).map_id, Category.id_comp]

private theorem underivedGlobalRectangle (F : RationalSheaves U) :
    (rationalGlobalSections_pushforwardIso f).hom.app ((P i).obj F) ≫
        (rationalGlobalSections_pushforwardIso i).hom.app F =
      (Γ B).map ((η i j g f h).hom.app F) ≫
        (rationalGlobalSections_pushforwardIso j).hom.app ((P g).obj F) ≫
        (rationalGlobalSections_pushforwardIso g).hom.app F := by
  let a := (rationalSheafPushforwardCompIso i f).hom.app F
  let b := (eqToIso (congrArg rationalSheafPushforward h)).hom.app F
  let c := (rationalSheafPushforwardCompIso g j).app F
  let v := (η i j g f h).hom.app F
  have h₁ := rationalGlobalSections_pushforwardIso_hom_app_comp i f F
  have h₂ := rationalGlobalSections_pushforwardIso_hom_app_comp g j F
  have h₃ : (rationalGlobalSections_pushforwardIso (i ≫ f)).hom.app F =
      (Γ B).map b ≫ (rationalGlobalSections_pushforwardIso (g ≫ j)).hom.app F :=
    equalPushforward_comp_sections h F
  have h₄ : v ≫ c.hom = a ≫ b := by
    change (a ≫ b ≫ c.inv) ≫ c.hom = a ≫ b
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let z := (rationalGlobalSections_pushforwardIso (g ≫ j)).hom.app F
  rw [h₁, h₂, h₃]
  change (Γ B).map a ≫ (Γ B).map b ≫ z = (Γ B).map v ≫ (Γ B).map c.hom ≫ z
  rw [← (Γ B).map_comp_assoc, ← (Γ B).map_comp_assoc, h₄]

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
      (ΓD B).map ((derivedDirectImageRectangleIso i j g f h).hom.app ((Q U).obj K)) ≫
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
  let r := (derivedDirectImageRectangleIso i j g f h).hom.app D₀
  have (n : ℤ) : Injective (L.obj.X n) := by change Injective ((P i).obj (K.obj.X n)); infer_instance
  have (n : ℤ) : Injective (W.obj.X n) := by change Injective ((P f).obj (L.obj.X n)); infer_instance
  let : IsIso a := isIso_rightDerivedUnit_of_injective (P i) K
  let : IsIso b := isIso_rightDerivedUnit_of_injective (P f) L
  let : IsIso ((γ B).app W) := isIso_rightDerivedUnit_of_injective (Γ B) W
  let u := (γ B).app W ≫ S.map b ≫ S.map ((R f).map a)
  have hr : b ≫ (R f).map a ≫ r = (Q B).map z ≫ d ≫ (R j).map c :=
    derivedDirectImageRectangleIso_unit i j g f h K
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
        rw [derivedSections_pushforwardIso_unit]; simp only [Category.assoc]
      _ = _ := by rw [QM.map_comp, Category.assoc, derivedSections_pushforwardIso_unit]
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
        rw [derivedSections_pushforwardIso_unit]; simp only [Category.assoc]
      _ = _ := by rw [derivedSections_pushforwardIso_unit]; simp only [QM.map_comp, Category.assoc]
  let : Epi u := by dsimp only [u]; infer_instance
  apply (cancel_epi u).mp
  change u ≫ (θ f).hom.app ((R i).obj D₀) ≫ (θ i).hom.app D₀ =
    u ≫ S.map r ≫ (θ j).hom.app ((R g).obj D₀) ≫ (θ g).hom.app D₀
  rw [h₁, h₂, cochainGlobalRectangle i j g f h K]

/-- The native sections comparisons commute around the actual rectangle. -/
theorem derivedSections_pushforwardIso_rectangle (A : D U) :
    (θ f).hom.app ((R i).obj A) ≫ (θ i).hom.app A =
      (ΓD B).map ((derivedDirectImageRectangleIso i j g f h).hom.app A) ≫
        (θ j).hom.app ((R g).obj A) ≫ (θ g).hom.app A := by
  let J := (InjectiveObject.ι (RationalSheaves U)).mapCochainComplexPlus
  have : (J ⋙ Q U).EssSurj := (CochainComplex.Plus.localizerMorphism (RationalSheaves U)).essSurj_of_hasRightResolutions (Q U)
  let K := (J ⋙ Q U).objPreimage A
  let e := (J ⋙ Q U).objObjPreimageIso A
  let l : (R i ⋙ R f) ⋙ ΓD B ⟶ ΓD U := (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (R i) (θ f).hom ≫ (θ i).hom
  let r : (R i ⋙ R f) ⋙ ΓD B ⟶ ΓD U := Functor.whiskerRight (derivedDirectImageRectangleIso i j g f h).hom _ ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (R g) (θ j).hom ≫ (θ g).hom
  have hl (A' : D U) : l.app A' = (θ f).hom.app ((R i).obj A') ≫ (θ i).hom.app A' := by
    change 𝟙 _ ≫ _ = _
    exact Category.id_comp _
  have hr (A' : D U) : r.app A' = (ΓD B).map ((derivedDirectImageRectangleIso i j g f h).hom.app A') ≫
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

#print axioms derivedDirectImageRectangleIso_unit
#print axioms derivedSections_pushforwardIso_rectangle

end

end MumfordUpstream.RationalOpenGlobalRectangle
