import Mumford.RationalCoefficientSheaves
import MumfordUpstream.DerivedExactCohomologyRectangle

/-! # Geometric homeomorphic direct image and exact restriction of rational scalars -/

namespace MumfordUpstream.RationalAdditiveDeck

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open MumfordUpstream.DerivedExactCohomologyRectangle MumfordUpstream.DerivedExactCohomologyFunctor

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 940000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab
private abbrev QSh := RationalSheaves
local instance ratDerived (X : TopCat.{0}) : HasDerivedCategory (QSh X) := HasDerivedCategory.standard _
local instance addDerived (X : TopCat.{0}) : HasDerivedCategory (ASh X) := HasDerivedCategory.standard _

variable {X Y : TopCat.{0}} (e : X ≅ Y)

private abbrev PQ := rationalSheafPushforward e.hom
private abbrev PA := TopCat.Sheaf.pushforward Ab e.hom
private abbrev V := rationalSheafForget
local instance pqAdditive : (PQ e).Additive where map_add := by intros; rfl
local instance paAdditive : (PA e).Additive where map_add := by intros; rfl
local instance pqEquivalence : (PQ e).IsEquivalence :=
  (rationalSheafPushforwardEquivalence e).isEquivalence_functor
local instance paEquivalence : (PA e).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (PA e) (TopCat.Sheaf.pushforward Ab e.inv)
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) e.hom_inv_id.symm))
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) e.inv_hom_id))).isEquivalence_functor

private abbrev η := rationalSheafForgetPushforwardIso e.hom

/-- Exact scalar restriction commutes with the actual homeomorphic direct image. -/
def rationalAdditiveDeckIso : (PQ e).rightDerivedFunctorPlus ⋙ (V Y).rightDerivedFunctorPlus ≅
    (V X).rightDerivedFunctorPlus ⋙ (PA e).rightDerivedFunctorPlus :=
  derivedExactRectangleIso (PQ e) (V Y) (V X) (PA e) (η e)

/-- The geometric deck map after scalar restriction is the termwise comparison
on the geometric cochain resolutions. -/
theorem rationalAdditiveDeckIso_unit (K : CochainComplex.Plus (QSh X)) :
    (V Y).rightDerivedFunctorPlusUnit.app ((PQ e).mapCochainComplexPlus.obj K) ≫
      (V Y).rightDerivedFunctorPlus.map ((PQ e).rightDerivedFunctorPlusUnit.app K) ≫
      (rationalAdditiveDeckIso e).hom.app ((DerivedCategory.Plus.Q (C := QSh X)).obj K) =
    (PA e).rightDerivedFunctorPlusUnit.app ((V X).mapCochainComplexPlus.obj K) ≫
      (PA e).rightDerivedFunctorPlus.map ((V X).rightDerivedFunctorPlusUnit.app K) := by
  let R := DerivedCategory.Plus.Q (C := ASh Y)
  let δ := (mapCochainComplexPlusCompNatIso (PQ e) (V Y) (η e)).hom.app K
  have hδ : δ = 𝟙 _ := by
    apply (CochainComplex.Plus.ι (ASh Y)).map_injective
    apply HomologicalComplex.Hom.ext
    funext j
    change δ.hom.f j = 𝟙 _
    exact mapCochainComplexPlusCompNatIso_hom_f (PQ e) (V Y) (η e) K j
  have h := derivedExactRectangleIso_unit (PQ e) (V Y) (V X) (PA e) (η e) K
  change _ = R.map δ ≫ (PA e).rightDerivedFunctorPlusUnit.app ((V X).mapCochainComplexPlus.obj K) ≫
    (PA e).rightDerivedFunctorPlus.map ((V X).rightDerivedFunctorPlusUnit.app K) at h
  rw [hδ, R.map_id, Category.id_comp] at h
  exact h

private abbrev aDeck (e : X ≅ X) := (PA e).rightDerivedFunctorPlus
private abbrev qDeck (e : X ≅ X) := (PQ e).rightDerivedFunctorPlus
private abbrev W := (V X).rightDerivedFunctorPlus

/-- The actual geometric pullback after forgetting rational scalar structure. -/
def forgetGeometricDeck (e : X ≅ X) {K : DerivedCategory.Plus (QSh X)} (δ : K ⟶ (qDeck e).obj K) :
    W.obj K ⟶ (aDeck e).obj (W.obj K) :=
  W.map δ ≫ (rationalAdditiveDeckIso e).hom.app K

/-- On each cohomology sheaf, forgetting the geometric pullback agrees with
the geometric pullback after forgetting scalar structure. -/
theorem forgetGeometricDeck_cohomology (e : X ≅ X) {K : DerivedCategory.Plus (QSh X)}
    (δ : K ⟶ (qDeck e).obj K) (n : ℤ) :
    let U := DerivedCategory.Plus.homologyFunctor (ASh X) n
    let T := DerivedCategory.Plus.homologyFunctor (QSh X) n
    let a := (derivedExactCohomologyNatIso (V X) n).hom
    let b := (derivedExactCohomologyNatIso (PA e) n).hom
    let c := (derivedExactCohomologyNatIso (PQ e) n).hom
    U.map (forgetGeometricDeck e δ) ≫ b.app (W.obj K) ≫ (PA e).map (a.app K) =
      a.app K ≫ (V X).map (T.map δ ≫ c.app K) ≫ (η e).hom.app (T.obj K) := by
  let U := DerivedCategory.Plus.homologyFunctor (ASh X) n
  let T := DerivedCategory.Plus.homologyFunctor (QSh X) n
  let a := (derivedExactCohomologyNatIso (V X) n).hom
  let b := (derivedExactCohomologyNatIso (PA e) n).hom
  let c := (derivedExactCohomologyNatIso (PQ e) n).hom
  let s := (rationalAdditiveDeckIso e).hom.app K
  have hs : U.map s ≫ b.app (W.obj K) ≫ (PA e).map (a.app K) =
      a.app ((qDeck e).obj K) ≫ (V X).map (c.app K) ≫ (η e).hom.app (T.obj K) :=
    derivedExactRectangleIso_cohomology (PQ e) (V X) (V X) (PA e) (η e) n K
  have h : U.map (W.map δ) ≫ a.app ((qDeck e).obj K) = a.app K ≫ (V X).map (T.map δ) := a.naturality δ
  change U.map (W.map δ ≫ s) ≫ b.app (W.obj K) ≫ (PA e).map (a.app K) =
    a.app K ≫ (V X).map (T.map δ ≫ c.app K) ≫ (η e).hom.app (T.obj K)
  rw [U.map_comp, Category.assoc, hs, (V X).map_comp, ← Category.assoc (U.map (W.map δ)), h]
  simp only [Category.assoc]

#print axioms rationalAdditiveDeckIso_unit
#print axioms forgetGeometricDeck_cohomology

end

end MumfordUpstream.RationalAdditiveDeck
