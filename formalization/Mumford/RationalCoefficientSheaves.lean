import Mumford.DeligneIntersectionBoundary
import Mumford.DerivedOpenSupport

/-! # Forgetting rational scalars on sheaves preserves injectives -/

namespace Mumford.RationalCoefficientSheaves

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex
open Mumford.DerivedOpenSupport

noncomputable section

local instance rationalHasSheafify (X : TopCat.{0}) :
    HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ) := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{0} ℚ)) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

private abbrev coeffForget : ModuleCat.{0} ℚ ⥤ AddCommGrpCat.{0} := forget₂ _ _

private abbrev intForget : ModuleCat.{0} ℤ ⥤ AddCommGrpCat.{0} := forget₂ _ _

private abbrev rationalization : AddCommGrpCat.{0} ⥤ ModuleCat.{0} ℚ :=
  intForget.inv ⋙ ModuleCat.extendScalars (Int.castRingHom ℚ)

private def coeffAdjunction : rationalization ⊣ coeffForget :=
  intForget.asEquivalence.symm.toAdjunction.comp (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom ℚ))

local instance coeffForgetRightAdjoint : coeffForget.IsRightAdjoint := coeffAdjunction.isRightAdjoint

private instance extensionPreservesMono :
    (ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom ℚ)).PreservesMonomorphisms where
  preserves f hf := by
    apply (ModuleCat.mono_iff_injective _).mpr
    change Function.Injective (f.hom.lTensor ℚ)
    exact Module.Flat.lTensor_preserves_injective_linearMap _ ((ModuleCat.mono_iff_injective f).mp hf)

/-- The actual underlying additive-group sheaf of a rational sheaf. -/
def rationalSheafForget (X : TopCat.{0}) : RationalSheaves X ⥤ X.Sheaf AddCommGrpCat.{0} :=
  sheafCompose (Opens.grothendieckTopology X) coeffForget

private def rationalSheafForgetAdjunction (X : TopCat.{0}) :
    Sheaf.composeAndSheafify (Opens.grothendieckTopology X) rationalization ⊣ rationalSheafForget X :=
  Sheaf.adjunction (Opens.grothendieckTopology X) coeffAdjunction

local instance sheafRationalizationPreservesMono (X : TopCat.{0}) :
    (Sheaf.composeAndSheafify (Opens.grothendieckTopology X) rationalization).PreservesMonomorphisms := by
  constructor
  intro A B f hf
  let J := Opens.grothendieckTopology X
  let F := sheafToPresheaf J AddCommGrpCat.{0}
  let W := (Functor.whiskeringRight (Opens X)ᵒᵖ AddCommGrpCat.{0} (ModuleCat.{0} ℚ)).obj rationalization
  have : Mono (F.map f) := Functor.map_mono F f
  have : Mono (W.map (F.map f)) := (NatTrans.mono_iff_mono_app _).2 fun V => by
    change Mono (rationalization.map ((F.map f).app V))
    have : Mono ((F.map f).app V) := (NatTrans.mono_iff_mono_app _).1 inferInstance V
    exact Functor.map_mono rationalization _
  exact Functor.map_mono (presheafToSheaf J (ModuleCat.{0} ℚ)) _

/-- Rational flatness implies injective rational sheaves remain injective as additive sheaves. -/
theorem rationalSheafForget_preservesInjectives (X : TopCat.{0}) :
    (rationalSheafForget X).PreservesInjectiveObjects :=
  @Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    _ _ _ _ _ _ (rationalSheafForgetAdjunction X) (sheafRationalizationPreservesMono X)

private abbrev coeffCoinduction : AddCommGrpCat.{0} ⥤ ModuleCat.{0} ℚ :=
  intForget.inv ⋙ ModuleCat.coextendScalars (Int.castRingHom ℚ)

private def coeffCoAdjunction : coeffForget ⊣ coeffCoinduction :=
  (ModuleCat.restrictCoextendScalarsAdj (Int.castRingHom ℚ)).comp intForget.asEquivalence.toAdjunction

local instance coeffCoinductionRightAdjoint : coeffCoinduction.IsRightAdjoint := coeffCoAdjunction.isRightAdjoint

local instance coeffForgetLeftAdjoint : coeffForget.IsLeftAdjoint := coeffCoAdjunction.isLeftAdjoint

instance rationalSheafForgetRightAdjoint (X : TopCat.{0}) : (rationalSheafForget X).IsRightAdjoint :=
  (rationalSheafForgetAdjunction X).isRightAdjoint

instance rationalSheafForgetLeftAdjoint (X : TopCat.{0}) : (rationalSheafForget X).IsLeftAdjoint := by
  let J := Opens.grothendieckTopology X
  let F := rationalSheafForget X
  let adj := sheafificationAdjunction J AddCommGrpCat.{0}
  let adjIso := @asIso _ _ _ _ adj.counit
    (sheafification_reflective (J := J) (D := AddCommGrpCat.{0}))
  let e : Sheaf.composeAndSheafify J coeffForget ≅ F :=
    Functor.isoWhiskerLeft F adjIso ≪≫ Functor.rightUnitor F
  exact ((Sheaf.adjunction J coeffCoAdjunction).ofNatIsoLeft e).isLeftAdjoint

instance rationalSheafForgetAdditive (X : TopCat.{0}) : (rationalSheafForget X).Additive :=
  Functor.additive_of_preserves_binary_products _

set_option maxHeartbeats 50000 in
/-- Forgetting scalars carries the constant rational sheaf to the additive
constant sheaf with underlying group `ℚ`. -/
def rationalSheafForgetConstantIso (X : TopCat.{0}) :
    (rationalSheafForget X).obj (constantRationalSheaf X) ≅
    (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℚ) :=
  (constantCommuteCompose (Opens.grothendieckTopology X) coeffForget).app (ModuleCat.of ℚ ℚ)

set_option backward.isDefEq.respectTransparency false in
/-- The coefficient isomorphism preserves the augmentation by constant sections. -/
theorem rationalSheafForgetConstantIso_unit (X : TopCat.{0}) :
    Functor.whiskerRight
        (toSheafify (Opens.grothendieckTopology X) ((Functor.const _).obj (ModuleCat.of ℚ ℚ))) coeffForget ≫
      (rationalSheafForgetConstantIso X).hom.hom =
      toSheafify (Opens.grothendieckTopology X) ((Functor.const _).obj (AddCommGrpCat.of ℚ)) := by
  let J := Opens.grothendieckTopology X
  let P := (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of ℚ ℚ)
  change Functor.whiskerRight (toSheafify J P) coeffForget ≫
    ((constantCommuteCompose J coeffForget).hom.app (ModuleCat.of ℚ ℚ)).hom = _
  rw [constantCommuteCompose_hom_app_hom, ← Category.assoc, sheafComposeIso_inv_fac, ← toSheafify_naturality]
  exact Category.id_comp _

/-- Formation of a stalk commutes with passage to the underlying additive group. -/
def rationalStalkForgetIso {X : TopCat.{0}} (x : X) (F : RationalSheaves X) :
    coeffForget.obj ((rationalStalkFunctor x).obj F) ≅
      TopCat.Presheaf.stalk (((rationalSheafForget X).obj F).obj) x :=
  preservesColimitIso coeffForget ((OpenNhds.inclusion x).op ⋙ F.obj)

/-- Pulling the underlying coefficients through open direct image is termwise identity. -/
def rationalSheafForgetPushforwardIso {U X : TopCat.{0}} (j : U ⟶ X) :
    rationalSheafPushforward j ⋙ rationalSheafForget X ≅
      rationalSheafForget U ⋙ TopCat.Sheaf.pushforward AddCommGrpCat.{0} j :=
  Iso.refl _

local instance rationalHasDerivedCategory (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) :=
  HasDerivedCategory.standard _

local instance additiveHasDerivedCategory (X : TopCat.{0}) : HasDerivedCategory (X.Sheaf AddCommGrpCat.{0}) :=
  HasDerivedCategory.standard _

local instance rationalPushforwardAdditive {U X : TopCat.{0}} (j : U ⟶ X) :
    (rationalSheafPushforward j).Additive where
  map_add := by intros; rfl

local instance additivePushforwardAdditive {U X : TopCat.{0}} (j : U ⟶ X) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{0} j).Additive where
  map_add := by intros; rfl

/-- The same coefficient comparison on derived direct images. The first comparison uses
exactness of forgetting coefficients, and the second uses its preservation of injectives. -/
def rationalSheafForgetDerivedPushforwardIso {U X : TopCat.{0}} (j : U ⟶ X) :
    derivedRationalPushforward j ⋙ (rationalSheafForget X).rightDerivedFunctorPlus ≅
      (rationalSheafForget U).rightDerivedFunctorPlus ⋙
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} j).rightDerivedFunctorPlus := by
  let F := rationalSheafPushforward j
  let G := rationalSheafForget X
  let K := rationalSheafForget U
  let W := TopCat.Sheaf.pushforward AddCommGrpCat.{0} j
  letI : K.PreservesInjectiveObjects := rationalSheafForget_preservesInjectives U
  let a := rightDerivedCompositionIsoOfExact F G
  let b := rightDerivedNatIso (rationalSheafForgetPushforwardIso j)
  exact a.symm ≪≫ b ≪≫ rightDerivedCompositionIsoOfPreservesInjectives K W

set_option backward.isDefEq.respectTransparency false in
/-- The derived coefficient rectangle preserves both canonical resolution units. -/
@[reassoc]
theorem rationalSheafForgetDerivedPushforwardIso_unit {U X : TopCat.{0}} (j : U ⟶ X)
    (L : CochainComplex.Plus (RationalSheaves U)) :
    (rationalSheafForget X).rightDerivedFunctorPlusUnit.app ((rationalSheafPushforward j).mapCochainComplexPlus.obj L) ≫
      (rationalSheafForget X).rightDerivedFunctorPlus.map ((rationalSheafPushforward j).rightDerivedFunctorPlusUnit.app L) ≫
      (rationalSheafForgetDerivedPushforwardIso j).hom.app (DerivedCategory.Plus.Q.obj L) =
    (TopCat.Sheaf.pushforward AddCommGrpCat.{0} j).rightDerivedFunctorPlusUnit.app
        ((rationalSheafForget U).mapCochainComplexPlus.obj L) ≫
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} j).rightDerivedFunctorPlus.map
        ((rationalSheafForget U).rightDerivedFunctorPlusUnit.app L) := by
  let F := rationalSheafPushforward j
  let G := rationalSheafForget X
  let K := rationalSheafForget U
  let W := TopCat.Sheaf.pushforward AddCommGrpCat.{0} j
  letI : K.PreservesInjectiveObjects := rationalSheafForget_preservesInjectives U
  let P := (DerivedCategory.Plus.Q (C := RationalSheaves U)).obj L
  let a := (rightDerivedCompositionIsoOfExact F G).app P
  let b := (rightDerivedNatIso (rationalSheafForgetPushforwardIso j)).app P
  let c := (rightDerivedCompositionIsoOfPreservesInjectives K W).app P
  let u := (F ⋙ G).rightDerivedFunctorPlusUnit.app L
  let v := (K ⋙ W).rightDerivedFunctorPlusUnit.app L
  have ha : u ≫ a.hom = G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj L) ≫
      G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app L) :=
    rightDerivedCompositionOfExact_unit_app F G L
  have hb : u ≫ b.hom = v := rightDerivedNatIso_refl_unit_app (F ⋙ G) L
  have hc : v ≫ c.hom = W.rightDerivedFunctorPlusUnit.app (K.mapCochainComplexPlus.obj L) ≫
      W.rightDerivedFunctorPlus.map (K.rightDerivedFunctorPlusUnit.app L) :=
    rightDerivedCompositionOfPreservesInjectives_unit_app K W L
  change G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj L) ≫
      G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app L) ≫ (a.inv ≫ b.hom ≫ c.hom) = _
  rw [← Category.assoc (G.rightDerivedFunctorPlusUnit.app _), ← ha]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc u, hb, hc]

end

end Mumford.RationalCoefficientSheaves
