import MumfordUpstream.OpenDeckRestriction
import MumfordUpstream.DerivedExactCohomologyRectangle

/-! # The regular restriction of a genuine rational derived deck morphism -/

namespace MumfordUpstream.RationalOpenDeckExact

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.OpenDeckRestriction MumfordUpstream.DerivedExactCohomologyRectangle
open MumfordUpstream.DerivedExactCohomologyFunctor

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 910000

private abbrev C := ModuleCat.{0} ℚ
local instance rationalHasSheafify (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) C := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget C) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)
local instance rationalPreservesFilteredColimits : PreservesFilteredColimitsOfSize.{0, 0} (forget C) :=
  preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
local instance qDerived (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _

private abbrev openRestriction {X : TopCat.{0}} (U : Opens X) := U.isOpenEmbedding.sheafPullback C

private theorem openRestriction_preservesFiniteLimits {X : TopCat.{0}} (U : Opens X) :
    PreservesFiniteLimits (openRestriction U) := by
  constructor
  intro J _ _
  let R := openRestriction U
  let T := sheafToPresheaf (Opens.grothendieckTopology (TopCat.of U)) C
  let : PreservesLimitsOfShape J (R ⋙ T) := inferInstanceAs (PreservesLimitsOfShape J
    (sheafToPresheaf (Opens.grothendieckTopology X) C ⋙
      (Functor.whiskeringLeft _ _ C).obj U.isOpenEmbedding.functor.op))
  let : T.Full := inferInstanceAs ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of U)) C).Full)
  let : T.Faithful := inferInstanceAs ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of U)) C).Faithful)
  exact preservesLimitsOfShape_of_reflects_of_preserves R T

private abbrev R {X : TopCat.{0}} (U : Opens X) := TopCat.Sheaf.pullback C U.inclusion'
local instance R_preservesFiniteLimits {X : TopCat.{0}} (U : Opens X) : PreservesFiniteLimits (R U) := by
  let : PreservesFiniteLimits (openRestriction U) := openRestriction_preservesFiniteLimits U
  exact preservesFiniteLimits_of_natIso (U.isOpenEmbedding.sheafPullbackIso C).symm
local instance R_preservesFiniteColimits {X : TopCat.{0}} (U : Opens X) : PreservesFiniteColimits (R U) := by
  dsimp only [R]
  infer_instance
local instance R_additive {X : TopCat.{0}} (U : Opens X) : (R U).Additive :=
  Functor.additive_of_preserves_binary_products _

private abbrev P {X : TopCat.{0}} (e : X ≅ X) := rationalSheafPushforward e.hom
local instance P_additive {X : TopCat.{0}} (e : X ≅ X) : (P e).Additive where
  map_add := by intros; rfl
local instance P_equivalence {X : TopCat.{0}} (e : X ≅ X) : (P e).IsEquivalence :=
  (rationalSheafPushforwardEquivalence e).isEquivalence_functor

variable {X : TopCat.{0}} (U : Opens X) (e : X ≅ X) (u : TopCat.of U ≅ TopCat.of U)
  (h : U.inclusion' ≫ e.hom = u.hom ≫ U.inclusion')

private abbrev M := RationalSheaves X
private abbrev N := RationalSheaves (TopCat.of U)
private abbrev H₁ (X : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (RationalSheaves X)
private abbrev H₂ := DerivedCategory.Plus.homologyFunctor (N U)
private abbrev DR := (R U).rightDerivedFunctorPlus
private abbrev DP := (P e).rightDerivedFunctorPlus
private abbrev DQ := (P u).rightDerivedFunctorPlus

/-- The genuine derived deck pullback on the restriction, obtained from the
actual natural comparison for homeomorphic direct images and an invariant open. -/
def restrictRationalDeck {A : DerivedCategory.Plus M} (δ : A ⟶ (DP e).obj A) :
    (DR U).obj A ⟶ (DQ U u).obj ((DR U).obj A) :=
  (DR U).map δ ≫ (derivedExactRectangleIso (P e) (R U) (R U) (P u)
    (openDeckTopologicalPullbackIso U e u h)).hom.app A

/-- Taking the cohomology of the genuinely restricted derived pullback gives
the usual geometric restriction of the cohomology-sheaf pullback. -/
theorem restrictRationalDeck_cohomology {A : DerivedCategory.Plus M} (δ : A ⟶ (DP e).obj A) (n : ℤ) :
    let a := (derivedExactCohomologyNatIso (R U) n).hom
    let b := (derivedExactCohomologyNatIso (P u) n).hom
    let c := (derivedExactCohomologyNatIso (P e) n).hom
    (H₂ U n).map (restrictRationalDeck U e u h δ) ≫ b.app ((DR U).obj A) ≫ (P u).map (a.app A) =
      a.app A ≫ (R U).map ((H₁ X n).map δ ≫ c.app A) ≫
        (openDeckTopologicalPullbackIso U e u h).hom.app ((H₁ X n).obj A) := by
  let a := (derivedExactCohomologyNatIso (R U) n).hom
  let b := (derivedExactCohomologyNatIso (P u) n).hom
  let c := (derivedExactCohomologyNatIso (P e) n).hom
  let T := H₂ U n
  let k := H₁ X n
  let η := openDeckTopologicalPullbackIso U e u h
  let s := (derivedExactRectangleIso (P e) (R U) (R U) (P u) η).hom.app A
  have hs : T.map s ≫ b.app ((DR U).obj A) ≫ (P u).map (a.app A) =
      a.app ((DP e).obj A) ≫ (R U).map (c.app A) ≫ η.hom.app (k.obj A) :=
    derivedExactRectangleIso_cohomology (P e) (R U) (R U) (P u) η n A
  have hn : T.map ((DR U).map δ) ≫ a.app ((DP e).obj A) = a.app A ≫ (R U).map (k.map δ) := a.naturality δ
  change T.map ((DR U).map δ ≫ s) ≫ b.app ((DR U).obj A) ≫ (P u).map (a.app A) =
    a.app A ≫ (R U).map (k.map δ ≫ c.app A) ≫ η.hom.app (k.obj A)
  rw [T.map_comp, Category.assoc, hs, (R U).map_comp, ← Category.assoc (T.map ((DR U).map δ)), hn]
  simp only [Category.assoc]

#print axioms restrictRationalDeck_cohomology

end

end MumfordUpstream.RationalOpenDeckExact
