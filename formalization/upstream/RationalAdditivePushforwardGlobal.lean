import MumfordUpstream.AdditiveOpenGlobalRectangle
import MumfordUpstream.RationalClosedShiftComparisons
import MumfordUpstream.RationalDerivedGlobalScalarDeck
import MumfordUpstream.DerivedPushforwardCoefficient
import MumfordUpstream.DerivedExactCohomologyFunctor

/-! The rational and additive global-section comparisons use the same
cochain maps for any continuous direct image. -/

namespace MumfordUpstream.RationalAdditivePushforwardGlobal

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves Mumford.CurveDerivedPushforward
open MumfordUpstream.AdditiveOpenGlobalRectangle MumfordUpstream.DerivedPushforwardCoefficient
open MumfordUpstream.RationalClosedShiftComparisons MumfordUpstream.RationalDerivedGlobalRectangle
open MumfordUpstream.RationalDerivedGlobalScalarDeck MumfordUpstream.DerivedExactCoefficientGlobalSquare
open MumfordUpstream.ZariskiLowDegreeLeray
open MumfordUpstream.DerivedExactCohomologyFunctor
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Qm := ModuleCat.{0} ℚ
private abbrev UA : Qm ⥤ Ab := forget₂ _ _
private abbrev R := RationalSheaves
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev V := rationalSheafForget
private abbrev J := rationalGlobalSections
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := rationalSheafPushforward f
private abbrev S {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward Ab f

local instance ratPushGlobalQDerived (X : TopCat.{0}) : HasDerivedCategory (R X) := HasDerivedCategory.standard _
local instance ratPushGlobalADerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance ratPushGlobalAbDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance ratPushGlobalModDerived : HasDerivedCategory Qm := HasDerivedCategory.standard _
local instance ratPushGlobalΓAdd (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
local instance ratPushGlobalJAdd (X : TopCat.{0}) : (J X).Additive := by
  let T := (sheafSections (Opens.grothendieckTopology X) Qm).obj (Opposite.op (⊤ : Opens X))
  let : T.Additive := ⟨by intros; rfl⟩
  exact Functor.additive_of_iso (rationalGlobalSections_topIso X).symm
local instance ratPushGlobalVInj (X : TopCat.{0}) : (V X).PreservesInjectiveObjects :=
  rationalSheafForget_preservesInjectives X
local instance ratPushGlobalPAdd {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive := ⟨by intros; rfl⟩
local instance ratPushGlobalSAdd {X Y : TopCat.{0}} (f : X ⟶ Y) : (S f).Additive := ⟨by intros; rfl⟩
local instance ratPushGlobalPInj {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).PreservesInjectiveObjects :=
  rationalPushforward_preservesInjectives f
local instance ratPushGlobalSInj {X Y : TopCat.{0}} (f : X ⟶ Y) : (S f).PreservesInjectiveObjects :=
  sheafPushforward_preservesInjectiveObjects f

private abbrev d {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] (F : C ⥤ D) [F.Additive] :=
  F.rightDerivedFunctorPlus
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := R X)
private abbrev φ {X Y : TopCat.{0}} (f : X ⟶ Y) := rationalSheafForgetPushforwardIso f
private abbrev ψ (X : TopCat.{0}) : J X ⋙ UA ≅ V X ⋙ Γ X :=
  Functor.isoWhiskerRight (rationalGlobalSections_topIso X) UA ≪≫ Iso.refl _
private abbrev α {X Y : TopCat.{0}} (f : X ⟶ Y) := rationalGlobalSections_pushforwardIso f
private abbrev β {X Y : TopCat.{0}} (f : X ⟶ Y) : S f ⋙ Γ Y ≅ Γ X := Iso.refl _

private theorem actualDerivedPushCoefficient_eq {X Y : TopCat.{0}} (f : X ⟶ Y) :
    derivedPushCoefficientIso (P f) (S f) (V X) (V Y) (φ f) =
      rationalSheafForgetDerivedPushforwardIso f := by
  let p := P f
  let s := S f
  let e := derivedPushCoefficientIso p s (V X) (V Y) (φ f)
  let e' := rationalSheafForgetDerivedPushforwardIso f
  apply Iso.ext
  apply NatTrans.ext
  funext T
  let I := (InjectiveObject.ι (R X)).mapCochainComplexPlus
  have : (I ⋙ Q X).EssSurj := (CochainComplex.Plus.localizerMorphism (R X)).essSurj_of_hasRightResolutions (Q X)
  let M := (I ⋙ Q X).objPreimage T
  let K := I.obj M
  let a := (I ⋙ Q X).objObjPreimageIso T
  have hK : e.hom.app ((Q X).obj K) = e'.hom.app ((Q X).obj K) := by
    have (n : ℤ) : Injective (K.obj.X n) := (M.obj.X n).property
    let u := p.rightDerivedFunctorPlusUnit.app K
    let v := (V Y).rightDerivedFunctorPlusUnit.app (p.mapCochainComplexPlus.obj K)
    let : IsIso u := isIso_rightDerivedUnit_of_injective p K
    let : IsIso v := isIso_rightDerivedUnit_of_exact (V Y) _
    let w := v ≫ (d (V Y)).map u
    have : Epi w := by dsimp only [w]; infer_instance
    apply (cancel_epi w).mp
    have h₁ := derivedPushCoefficientIso_unit p s (V X) (V Y) (φ f) K
    have h₂ := rationalSheafForgetDerivedPushforwardIso_unit f K
    have hz : (mapCochainComplexPlusCompNatIso p (V Y) (φ f)).hom.app K = 𝟙 _ := by
      apply (CochainComplex.Plus.ι (A Y)).map_injective
      apply HomologicalComplex.Hom.ext
      funext n
      change ((mapCochainComplexPlusCompNatIso p (V Y) (φ f)).hom.app K).hom.f n = 𝟙 _
      rw [mapCochainComplexPlusCompNatIso_hom_f]
      rfl
    let QA := DerivedCategory.Plus.Q (C := A Y)
    let t := (mapCochainComplexPlusCompNatIso p (V Y) (φ f)).hom.app K
    let z := (s.rightDerivedFunctorPlusUnit.app ((V X).mapCochainComplexPlus.obj K)) ≫
      (d s).map ((V X).rightDerivedFunctorPlusUnit.app K)
    have hq : QA.map t = 𝟙 _ := (congrArg QA.map hz).trans (QA.map_id _)
    have hb : QA.map t ≫ z = z := (congrArg (· ≫ z) hq).trans (Category.id_comp z)
    exact ((Category.assoc _ _ _).trans (h₁.trans hb)).trans (((Category.assoc _ _ _).trans h₂).symm)
  let F := d p ⋙ d (V Y)
  apply (cancel_epi (F.mapIso a).hom).mp
  exact (e.hom.naturality a.hom).trans
    ((congrArg (· ≫ (d (V X) ⋙ d s).map a.hom) hK).trans (e'.hom.naturality a.hom).symm)

private theorem underivedSquare {X Y : TopCat.{0}} (f : X ⟶ Y) (L : R X) :
    UA.map ((α f).hom.app L) ≫ (ψ X).hom.app L =
      (ψ Y).hom.app ((P f).obj L) ≫ (Γ Y).map ((φ f).hom.app L) ≫ (β f).hom.app ((V X).obj L) := by
  let a := (rationalGlobalSections_topIso X).app L
  let b := (rationalGlobalSections_topIso Y).hom.app ((P f).obj L)
  have hp : (α f).hom.app L = b ≫ a.inv := by
    change b ≫ 𝟙 _ ≫ a.inv = b ≫ a.inv
    exact congrArg (b ≫ ·) (Category.id_comp _)
  have h₁ : (ψ X).hom.app L = UA.map a.hom := Category.comp_id _
  have h₂ : (ψ Y).hom.app ((P f).obj L) = UA.map b := Category.comp_id _
  have h₃ : (Γ Y).map ((φ f).hom.app L) = 𝟙 ((Γ Y).obj ((V Y).obj ((P f).obj L))) :=
    (Γ Y).map_id ((V Y).obj ((P f).obj L))
  rw [hp, h₁, h₂, UA.map_comp, h₃]
  let t := UA.mapIso a
  let Z := (Γ X).obj ((V X).obj L)
  change (UA.map b ≫ t.inv) ≫ t.hom = UA.map b ≫ 𝟙 Z ≫ 𝟙 Z
  calc
    _ = UA.map b ≫ 𝟙 Z := (Category.assoc _ _ _).trans (congrArg (UA.map b ≫ ·) t.inv_hom_id)
    _ = _ := congrArg (UA.map b ≫ ·) (Category.id_comp (𝟙 Z)).symm

/-- The canonical derived sections of a rational direct image agree with
the same derived sections after forgetting scalars. -/
theorem rationalAdditivePushforwardGlobal {X Y : TopCat.{0}} (f : X ⟶ Y)
    (L : DerivedCategory.Plus (R X)) :
    (d UA).map ((derivedSections_pushforwardIso f).hom.app L) ≫
      (rationalDerivedGlobalScalarIso X).hom.app L =
    (rationalDerivedGlobalScalarIso Y).hom.app ((d (P f)).obj L) ≫
      (d (Γ Y)).map ((rationalSheafForgetDerivedPushforwardIso f).hom.app L) ≫
      (additiveDerivedSections_pushforwardIso f).hom.app ((d (V X)).obj L) := by
  have h := derivedPushforwardGammaSquare (P f) (S f) (V X) (V Y) (φ f)
    (J X) (J Y) (Γ X) (Γ Y) UA (α f) (β f) (ψ X) (ψ Y) (underivedSquare f) L
  have hAdd : derivedPushSectionsIso (S f) (Γ Y) (Γ X) (β f) =
      additiveDerivedSections_pushforwardIso f := by
    apply Iso.ext
    change _ ≫ (rightDerivedNatIso (β f)).hom = _
    rw [show (rightDerivedNatIso (β f)).hom = 𝟙 _ from rightDerivedNatIso_refl_hom (Γ X),Category.comp_id]
    rfl
  rw [actualDerivedPushCoefficient_eq f,hAdd] at h
  exact h

#print axioms rationalAdditivePushforwardGlobal

private abbrev HA := DerivedCategory.Plus.homologyFunctor Ab
private abbrev HQ := DerivedCategory.Plus.homologyFunctor Qm
private abbrev cohomA (X : TopCat.{0}) (n : ℤ) := d (Γ X) ⋙ HA n
private abbrev cohomQ (X : TopCat.{0}) (n : ℤ) := d (J X) ⋙ HQ n

/-- Rational global cohomology, read from its additive realization. -/
def rationalAdditiveGlobalCohomology (X : TopCat.{0}) (n : ℤ) (L : DerivedCategory.Plus (R X)) :
    (cohomA X n).obj ((d (V X)).obj L) ≅ UA.obj ((cohomQ X n).obj L) :=
  (HA n).mapIso ((rationalDerivedGlobalScalarIso X).app L).symm ≪≫
    (derivedExactCohomologyNatIso UA n).app ((d (J X)).obj L)

theorem rationalAdditivePushforwardCohomology {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℤ)
    (L : DerivedCategory.Plus (R X)) :
    let c := (rationalSheafForgetDerivedPushforwardIso f).app L
    (cohomA Y n).map c.inv ≫
      (rationalAdditiveGlobalCohomology Y n ((d (P f)).obj L)).hom ≫
      UA.map (hypercohomology_pushforwardIso f n L).hom =
    (HA n).map ((additiveDerivedSections_pushforwardIso f).hom.app ((d (V X)).obj L)) ≫
      (rationalAdditiveGlobalCohomology X n L).hom := by
  intro c
  let η := (rationalDerivedGlobalScalarIso X).app L
  let η' := (rationalDerivedGlobalScalarIso Y).app ((d (P f)).obj L)
  let G := d (Γ Y)
  let a := (additiveDerivedSections_pushforwardIso f).hom.app ((d (V X)).obj L)
  let b := (derivedSections_pushforwardIso f).hom.app L
  let k := d UA
  let H := HA n
  let e := (derivedExactCohomologyNatIso UA n).hom
  have h : k.map b ≫ η.hom = η'.hom ≫ G.map c.hom ≫ a :=
    rationalAdditivePushforwardGlobal f L
  have hx : G.map c.inv ≫ η'.inv ≫ k.map b = a ≫ η.inv := by
    apply (cancel_mono η.hom).mp
    rw [Category.assoc,Category.assoc,h]
    simp only [Category.assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id_map_assoc,Iso.inv_hom_id,Category.comp_id]
  have hn : H.map (k.map b) ≫ e.app ((d (J X)).obj L) =
    e.app ((d (J Y)).obj ((d (P f)).obj L)) ≫ UA.map ((HQ n).map b) := e.naturality b
  change H.map (G.map c.inv) ≫ H.map η'.inv ≫
      e.app ((d (J Y)).obj ((d (P f)).obj L)) ≫ UA.map ((HQ n).map b) =
    H.map a ≫ H.map η.inv ≫ e.app ((d (J X)).obj L)
  rw [← hn,← H.map_comp_assoc,← H.map_comp_assoc]
  have hx' : (G.map c.inv ≫ η'.inv) ≫ k.map b = a ≫ η.inv := (Category.assoc _ _ _).trans hx
  exact (congrArg (fun w => H.map w ≫ e.app ((d (J X)).obj L)) hx').trans
    (H.map_comp_assoc _ _ _)

#print axioms rationalAdditivePushforwardCohomology

end
end MumfordUpstream.RationalAdditivePushforwardGlobal
