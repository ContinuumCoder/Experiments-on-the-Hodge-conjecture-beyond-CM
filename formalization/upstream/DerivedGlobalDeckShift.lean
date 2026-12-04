import MumfordUpstream.DerivedCompositeShift
import MumfordUpstream.AdditiveGlobalDeck

/-! # The geometric global action and its degree shift -/

namespace MumfordUpstream.DerivedGlobalDeckShift

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open MumfordUpstream.DerivedCompositeShift MumfordUpstream.AdditiveGlobalDeck
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

local instance (priority := 2000) standardDerivedShift {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] (F : A ⥤ B) [F.Additive] :
    F.rightDerivedFunctorPlus.CommShift ℤ := standardRightDerivedCommShift F

section GeometricAction

variable {C D : Type*} [Category C] [Category D] [HasShift C ℤ] [HasShift D ℤ]
  (P : C ⥤ C) (Γ : C ⥤ D) [P.CommShift ℤ] [Γ.CommShift ℤ]
  (θ : P ⋙ Γ ≅ Γ) [NatTrans.CommShift θ.hom ℤ]

/-- The map on derived global sections induced by an actual deck comparison. -/
def globalGeometricAction {X : C} (δ : P.obj X ⟶ X) : Γ.obj X ⟶ Γ.obj X :=
  θ.inv.app X ≫ Γ.map δ

/-- The deck comparison transported to the degree shift uses the specified
shift comparison of the deck functor. -/
def geometricDeckShift {X : C} (δ : P.obj X ⟶ X) (a : ℤ) : P.obj (X⟦a⟧) ⟶ X⟦a⟧ :=
  (P.commShiftIso a).hom.app X ≫ δ⟦a⟧'

/-- The geometric action on global sections commutes with the usual degree shift. -/
theorem globalGeometricAction_shift {X : C} (δ : P.obj X ⟶ X) (a : ℤ) :
    globalGeometricAction P Γ θ (geometricDeckShift P δ a) ≫ (Γ.commShiftIso a).hom.app X =
      (Γ.commShiftIso a).hom.app X ≫ (globalGeometricAction P Γ θ δ)⟦a⟧' := by
  let e := (Γ.commShiftIso a).hom
  let b := (P.commShiftIso a).hom.app X
  let T := shiftFunctor D a
  have hd : Γ.map (δ⟦a⟧') ≫ e.app X = e.app (P.obj X) ≫ T.map (Γ.map δ) := e.naturality δ
  have hθ : e.app X ≫ T.map (θ.inv.app X) = θ.inv.app (X⟦a⟧) ≫ Γ.map b ≫ e.app (P.obj X) := by
    simpa only [T, e, b, Functor.commShiftIso_comp_hom_app, Category.assoc] using NatTrans.shift_app_comm θ.inv a X
  change (θ.inv.app (X⟦a⟧) ≫ Γ.map (b ≫ δ⟦a⟧')) ≫ e.app X = e.app X ≫ T.map (θ.inv.app X ≫ Γ.map δ)
  rw [Γ.map_comp, T.map_comp]
  calc
    _ = (θ.inv.app (X⟦a⟧) ≫ Γ.map b) ≫ (Γ.map (δ⟦a⟧') ≫ e.app X) := by simp only [Category.assoc]
    _ = (θ.inv.app (X⟦a⟧) ≫ Γ.map b ≫ e.app (P.obj X)) ≫ T.map (Γ.map δ) := by
      rw [hd]; simp only [Category.assoc]
    _ = _ := by rw [← hθ]; simp only [Category.assoc]

/-- The map on derived global sections in the geometric pullback direction. -/
def globalGeometricPullback {X : C} (δ : X ⟶ P.obj X) : Γ.obj X ⟶ Γ.obj X :=
  Γ.map δ ≫ θ.hom.app X

/-- Shifting a geometric pullback uses the inverse exact shift comparison. -/
def geometricPullbackShift {X : C} (δ : X ⟶ P.obj X) (a : ℤ) : X⟦a⟧ ⟶ P.obj (X⟦a⟧) :=
  δ⟦a⟧' ≫ (P.commShiftIso a).inv.app X

/-- Derived global pullback commutes with the canonical degree shift. -/
theorem globalGeometricPullback_shift {X : C} (δ : X ⟶ P.obj X) (a : ℤ) :
    globalGeometricPullback P Γ θ (geometricPullbackShift P δ a) ≫ (Γ.commShiftIso a).hom.app X =
      (Γ.commShiftIso a).hom.app X ≫ (globalGeometricPullback P Γ θ δ)⟦a⟧' := by
  let e := (Γ.commShiftIso a).hom
  let b := (P.commShiftIso a).app X
  let T := shiftFunctor D a
  have hd : Γ.map (δ⟦a⟧') ≫ e.app (P.obj X) = e.app X ≫ T.map (Γ.map δ) := e.naturality δ
  have hθ : Γ.map b.hom ≫ e.app (P.obj X) ≫ T.map (θ.hom.app X) = θ.hom.app (X⟦a⟧) ≫ e.app X := by
    simpa only [T, e, b, Iso.app_hom, Functor.commShiftIso_comp_hom_app, Category.assoc] using
      NatTrans.shift_app_comm θ.hom a X
  have hv : Γ.map b.inv ≫ θ.hom.app (X⟦a⟧) ≫ e.app X = e.app (P.obj X) ≫ T.map (θ.hom.app X) := by
    rw [← hθ, ← Γ.map_comp_assoc, b.inv_hom_id, Γ.map_id, Category.id_comp]
  change (Γ.map (δ⟦a⟧' ≫ b.inv) ≫ θ.hom.app (X⟦a⟧)) ≫ e.app X = e.app X ≫ T.map (Γ.map δ ≫ θ.hom.app X)
  rw [Γ.map_comp, T.map_comp]
  calc
    _ = Γ.map (δ⟦a⟧') ≫ (Γ.map b.inv ≫ θ.hom.app (X⟦a⟧) ≫ e.app X) := by simp only [Category.assoc]
    _ = (Γ.map (δ⟦a⟧') ≫ e.app (P.obj X)) ≫ T.map (θ.hom.app X) := by rw [hv]; simp only [Category.assoc]
    _ = _ := by rw [hd, Category.assoc]

end GeometricAction

private abbrev M := ModuleCat.{0} ℚ
private abbrev S := RationalSheaves
private abbrev Γ := rationalGlobalSections
private abbrev P := @rationalSheafPushforward

local instance sheafDerived (X : TopCat.{0}) : HasDerivedCategory (S X) := HasDerivedCategory.standard _
local instance moduleDerived : HasDerivedCategory M := HasDerivedCategory.standard _
local instance globalSectionsRightAdjoint (X : TopCat.{0}) : (Γ X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) M).isRightAdjoint
local instance globalSectionsAdditive (X : TopCat.{0}) : (Γ X).Additive :=
  Functor.additive_of_preserves_binary_products _
local instance pushforwardAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive where
  map_add := by intros; rfl
local instance pushforwardEquivalence {X Y : TopCat.{0}} (e : X ≅ Y) : (P e.hom).IsEquivalence :=
  (rationalSheafPushforwardEquivalence e).isEquivalence_functor
local instance rationalGammaCommShift (X : TopCat.{0}) : (derivedRationalGlobalSections X).CommShift ℤ := by
  change (Γ X).rightDerivedFunctorPlus.CommShift ℤ
  exact standardRightDerivedCommShift (Γ X)
local instance rationalPushCommShift {X Y : TopCat.{0}} (f : X ⟶ Y) : (derivedRationalPushforward f).CommShift ℤ := by
  change (P f).rightDerivedFunctorPlus.CommShift ℤ
  exact standardRightDerivedCommShift (P f)

/-- The canonical rational global comparison for a homeomorphism commutes
with the canonical shifts of the genuine functors. -/
theorem rationalDerivedGlobalSectionsPushforwardIso_commShift {X Y : TopCat.{0}} (e : X ≅ Y) :
    NatTrans.CommShift (derivedRationalGlobalSectionsPushforwardIso e).hom ℤ :=
  rightDerivedCompositeComparison_commShift (P e.hom) (Γ Y) (Γ X) (rationalGlobalSections_pushforwardIso e.hom)

private theorem rightDerivedNatIso_refl_hom {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] [EnoughInjectives B]
    (F : A ⥤ B) [F.Additive] : (rightDerivedNatIso (Iso.refl F)).hom = 𝟙 _ := by
  apply Functor.rightDerived_ext _ F.rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso A)
  apply NatTrans.ext
  funext K
  change F.rightDerivedFunctorPlusUnit.app K ≫
      (rightDerivedNatIso (Iso.refl F)).hom.app ((DerivedCategory.Plus.Q (C := A)).obj K) =
    F.rightDerivedFunctorPlusUnit.app K ≫ 𝟙 _
  rw [rightDerivedNatIso_refl_unit_app, Category.comp_id]

private abbrev Ab := AddCommGrpCat.{0}
private abbrev AS (X : TopCat.{0}) := X.Sheaf Ab
private abbrev AΓ := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor
private abbrev AP {X Y : TopCat.{0}} (e : X ≅ Y) := TopCat.Sheaf.pushforward Ab e.hom
local instance asDerived (X : TopCat.{0}) : HasDerivedCategory (AS X) := HasDerivedCategory.standard _
local instance abDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance apAdditive {X Y : TopCat.{0}} (e : X ≅ Y) : (AP e).Additive where map_add := by intros; rfl
local instance apEquivalence {X Y : TopCat.{0}} (e : X ≅ Y) : (AP e).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (AP e) (TopCat.Sheaf.pushforward Ab e.inv)
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) e.hom_inv_id.symm))
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) e.inv_hom_id))).isEquivalence_functor

/-- The genuine additive global comparison used for supported singular
cochains also preserves the canonical degree shifts. -/
theorem additiveDerivedGlobalPushforwardIso_commShift {X Y : TopCat.{0}} (e : X ≅ Y) :
    NatTrans.CommShift (additiveDerivedGlobalPushforwardIso e).hom ℤ := by
  let F := AP e
  let G := AΓ Y
  let H := AΓ X
  let c : F ⋙ G ≅ H := Iso.refl _
  have h := rightDerivedCompositeComparison_commShift F G H c
  have hc : (rightDerivedNatIso c).hom = 𝟙 _ := rightDerivedNatIso_refl_hom (F ⋙ G)
  have ha : (((rightDerivedCompositionIsoOfPreservesInjectives F G).symm ≪≫ rightDerivedNatIso c).hom) =
      (additiveDerivedGlobalPushforwardIso e).hom := by
    change (rightDerivedCompositionIsoOfPreservesInjectives F G).inv ≫ (rightDerivedNatIso c).hom = _
    rw [hc, Category.comp_id]
    rfl
  exact ha ▸ h

#print axioms globalGeometricAction_shift
#print axioms globalGeometricPullback_shift
#print axioms rationalDerivedGlobalSectionsPushforwardIso_commShift
#print axioms additiveDerivedGlobalPushforwardIso_commShift

end

end MumfordUpstream.DerivedGlobalDeckShift
