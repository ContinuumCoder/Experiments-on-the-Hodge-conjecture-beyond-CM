import MumfordUpstream.DerivedExactCoefficientGlobalSquare
import MumfordUpstream.RationalAdditiveDeck
import MumfordUpstream.AdditiveGlobalDeck

/-! # Global sections preserve the actual deck action under scalar restriction -/

namespace MumfordUpstream.RationalDerivedGlobalScalarDeck

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open MumfordUpstream.DerivedExactCoefficientGlobalSquare
open MumfordUpstream.RationalAdditiveDeck MumfordUpstream.AdditiveGlobalDeck
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev M := ModuleCat.{0} ℚ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev U : M ⥤ Ab := forget₂ _ _
private abbrev QSh := RationalSheaves
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab
private abbrev V := rationalSheafForget
private abbrev J := rationalGlobalSections
private abbrev L := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor
private abbrev d {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] (F : C ⥤ D) [F.Additive] :=
  F.rightDerivedFunctorPlus

local instance aDerived (X : TopCat.{0}) : HasDerivedCategory (ASh X) := HasDerivedCategory.standard _
local instance qDerived (X : TopCat.{0}) : HasDerivedCategory (QSh X) := HasDerivedCategory.standard _
local instance abDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance modDerived : HasDerivedCategory M := HasDerivedCategory.standard _
local instance vPreservesInjective (X : TopCat.{0}) : (V X).PreservesInjectiveObjects := rationalSheafForget_preservesInjectives X
local instance jAdditive (X : TopCat.{0}) : (J X).Additive := by
  let T := (sheafSections (Opens.grothendieckTopology X) M).obj (Opposite.op (⊤ : Opens X))
  let : T.Additive := ⟨by intros; rfl⟩
  exact Functor.additive_of_iso (rationalGlobalSections_topIso X).symm

variable {X : TopCat.{0}} (e : X ≅ X)

private abbrev P := rationalSheafPushforward e.hom
private abbrev S := TopCat.Sheaf.pushforward Ab e.hom
local instance pAdditive : (P e).Additive where map_add := by intros; rfl
local instance sAdditive : (S e).Additive where map_add := by intros; rfl
local instance pEquiv : (P e).IsEquivalence := (rationalSheafPushforwardEquivalence e).isEquivalence_functor
local instance sEquiv : (S e).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (S e) (TopCat.Sheaf.pushforward Ab e.inv)
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) e.hom_inv_id.symm))
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) e.inv_hom_id))).isEquivalence_functor

private abbrev ψ (X : TopCat.{0}) : J X ⋙ U ≅ V X ⋙ L X :=
  Functor.isoWhiskerRight (rationalGlobalSections_topIso X) U ≪≫ Iso.refl _
private abbrev α := rationalGlobalSections_pushforwardIso e.hom
private abbrev β : S e ⋙ L X ≅ L X := Iso.refl _
private abbrev φ := rationalSheafForgetPushforwardIso e.hom

/-- The derived comparison for forgetting rational coefficients preserves
the native whole-space sections on both coefficient sites. -/
def rationalDerivedGlobalScalarIso (X : TopCat.{0}) : d (J X) ⋙ d U ≅ d (V X) ⋙ d (L X) :=
  derivedExactCoefficientGammaIso (V X) (J X) (L X) U (ψ X)

private theorem underivedSquare (A : QSh X) :
    U.map ((α e).hom.app A) ≫ (ψ X).hom.app A =
      (ψ X).hom.app ((P e).obj A) ≫ (L X).map ((φ e).hom.app A) ≫ (β e).hom.app ((V X).obj A) := by
  let a := (rationalGlobalSections_topIso X).app A
  let b := (rationalGlobalSections_topIso X).hom.app ((P e).obj A)
  have hp : (α e).hom.app A = b ≫ a.inv := by
    change b ≫ 𝟙 _ ≫ a.inv = b ≫ a.inv
    exact congrArg (b ≫ ·) (Category.id_comp _)
  have h₁ : (ψ X).hom.app A = U.map a.hom := Category.comp_id _
  have h₂ : (ψ X).hom.app ((P e).obj A) = U.map b := Category.comp_id _
  have h₃ : (L X).map ((φ e).hom.app A) = 𝟙 ((L X).obj ((V X).obj ((P e).obj A))) :=
    (L X).map_id ((V X).obj ((P e).obj A))
  rw [hp, h₁, h₂, U.map_comp, h₃]
  let t := U.mapIso a
  let Y := (L X).obj ((V X).obj ((P e).obj A))
  let Z := (L X).obj ((V X).obj A)
  change (U.map b ≫ t.inv) ≫ t.hom = U.map b ≫ 𝟙 Y ≫ 𝟙 Z
  calc
    _ = U.map b ≫ 𝟙 Z := (Category.assoc _ _ _).trans (congrArg (U.map b ≫ ·) t.inv_hom_id)
    _ = _ := congrArg (U.map b ≫ ·) (Category.id_comp (𝟙 Z)).symm

private theorem additiveComparison : (derivedSectionsRelabelIso (S e) (L X) (β e)).hom =
    (additiveDerivedGlobalPushforwardIso e).hom := by
  have h₁ : (rightDerivedNatIso (β e)).hom = 𝟙 _ := rightDerivedNatIso_refl_hom (L X)
  change (rightDerivedCompositionIsoOfPreservesInjectives (S e) (L X)).inv ≫ (rightDerivedNatIso (β e)).hom = _
  rw [h₁, Category.comp_id]
  rfl

/-- After deriving, forgetting rational scalars intertwines the actual deck
map on global sections of any geometric derived pullback. -/
theorem rationalDerivedGlobalScalarIso_geometricAction
    {A : DerivedCategory.Plus (QSh X)} (δ : A ⟶ (d (P e)).obj A) :
    let θq := (derivedRationalGlobalSectionsPushforwardIso e).hom.app A
    let θa := (additiveDerivedGlobalPushforwardIso e).hom.app ((d (V X)).obj A)
    let z := (rationalDerivedGlobalScalarIso X).hom.app A
    (d U).map ((d (J X)).map δ ≫ θq) ≫ z =
      z ≫ (d (L X)).map (forgetGeometricDeck e δ) ≫ θa := by
  let q := (derivedRationalGlobalSectionsPushforwardIso e).hom
  let a := (additiveDerivedGlobalPushforwardIso e).hom
  let z := (rationalDerivedGlobalScalarIso X).hom
  let w := (rationalAdditiveDeckIso e).hom.app A
  let Pq := d (P e)
  let T := d U
  let Γq := d (J X)
  let Γa := d (L X)
  let F := d (V X)
  have hc := derivedExactCoefficientGammaIso_square (P e) (S e) (V X) (J X) (L X) U
    (α e) (β e) (φ e) (ψ X) (underivedSquare e) A
  rw [additiveComparison e] at hc
  have h : T.map (q.app A) ≫ z.app A = z.app (Pq.obj A) ≫ Γa.map w ≫ a.app (F.obj A) := hc
  have hn : T.map (Γq.map δ) ≫ z.app (Pq.obj A) = z.app A ≫ Γa.map (F.map δ) := z.naturality δ
  change T.map (Γq.map δ ≫ q.app A) ≫ z.app A = z.app A ≫ Γa.map (F.map δ ≫ w) ≫ a.app (F.obj A)
  rw [T.map_comp, Category.assoc, h, Γa.map_comp, ← Category.assoc (T.map (Γq.map δ)), hn]
  simp only [Category.assoc]

#print axioms rationalDerivedGlobalScalarIso_geometricAction

end

end MumfordUpstream.RationalDerivedGlobalScalarDeck
