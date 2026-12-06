import MumfordUpstream.CurveBettiCochainModel
import MumfordUpstream.SingularSheafPullback

/-! Pullback of the rational Betti models for two families over one base. -/

namespace MumfordUpstream.FamilyBettiPullback

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.RationalOpenCochainComparison
open MumfordUpstream.CurveBettiCochainModel
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev K := Basic.singularCochains Q
private abbrev pull := @Functor.singularPullback ℚ _ Q

local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) :=
  HasDerivedCategory.standard _
local instance (S : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology S) R := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget R) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)
local instance (S : TopCat.{0}) :
    (presheafToSheaf (Opens.grothendieckTopology S) R).Additive :=
  Functor.additive_of_preserves_binary_products _

variable {X Y S : TopCat.{0}} {f : X ⟶ S} {g : Y ⟶ S} (a : Y ⟶ X)
  (w : a ≫ f = g)

/-- The actual map between inverse images of a base open. -/
def mapOnPreimages (U : Opens S) : TopCat.of ((Opens.map g).obj U) ⟶
    TopCat.of ((Opens.map f).obj U) := by
  let F (y : (Opens.map g).obj U) : (Opens.map f).obj U := ⟨a y.val, by
    change f (a y.val) ∈ U
    have h : f (a y.val) = g y.val := congrArg (fun p : Y ⟶ S => p y.val) w
    rw [h]
    exact y.property⟩
  exact TopCat.ofHom ⟨F, (a.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem mapOnPreimages_comp_inclusion (U : Opens S) :
    mapOnPreimages a w U ≫ ((Opens.map f).obj U).inclusion' =
      ((Opens.map g).obj U).inclusion' ≫ a := by
  ext y
  rfl

theorem mapOnPreimages_naturality {U V : Opens S} (r : U ⟶ V) :
    mapOnPreimages a w U ≫ (Opens.toTopCat X).map ((Opens.map f).map r) =
      (Opens.toTopCat Y).map ((Opens.map g).map r) ≫ mapOnPreimages a w V := by
  ext y
  rfl

/-- On each inverse image the cochain operation is ordinary singular pullback. -/
def familyBettiPresheafPullback : bettiPresheafComplex f ⟶ bettiPresheafComplex g where
  f n :=
    { app := fun U => (pull (mapOnPreimages a w U.unop)).f n
      naturality := fun U V r => by
        let ix := (Opens.toTopCat X).map ((Opens.map f).map r.unop)
        let iy := (Opens.toTopCat Y).map ((Opens.map g).map r.unop)
        let u := mapOnPreimages a w V.unop
        let v := mapOnPreimages a w U.unop
        change (pull ix).f n ≫ (pull u).f n = (pull v).f n ≫ (pull iy).f n
        exact congrArg (fun k => k.f n)
          ((Functor.singularPullback_comp Q u ix).symm.trans
            ((congrArg pull (mapOnPreimages_naturality a w r.unop)).trans
              (Functor.singularPullback_comp Q iy v))) }
  comm' i j _ := by
    apply NatTrans.ext
    funext U
    exact (pull (mapOnPreimages a w U.unop)).comm i j

def familyBettiSheafPullback : bettiSheafComplex f ⟶ bettiSheafComplex g :=
  ((presheafToSheaf (Opens.grothendieckTopology S) R).mapHomologicalComplex (.up ℕ)).map
    (familyBettiPresheafPullback a w)

theorem bettiSectionMap_familyPullback (U : Opens S) :
    bettiSectionMap f U ≫ ((rationalSheafSections U).mapHomologicalComplex (.up ℕ)).map
      (familyBettiSheafPullback a w) = pull (mapOnPreimages a w U) ≫ bettiSectionMap g U := by
  apply HomologicalComplex.Hom.ext
  funext n
  let η := (sheafificationAdjunction (Opens.grothendieckTopology S) R).unit
  exact (NatTrans.congr_app (η.naturality ((familyBettiPresheafPullback a w).f n)) (op U)).symm

def familyBettiPlusPullback : bettiPlusComplex f ⟶ bettiPlusComplex g :=
  ⟨HomologicalComplex.extendMap (familyBettiSheafPullback a w) ComplexShape.embeddingUpNat⟩

variable [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  [LocallyPathConnectedSpace Y] [StronglyLocallyContractibleSpace Y] [MetrizableSpace Y]

/-- Pullback expressed on the native derived direct images of constants. -/
def familyDerivedPullback (I : InjectiveResolution (constantRationalSheaf X))
    (J : InjectiveResolution (constantRationalSheaf Y)) : directImageConstant f ⟶ directImageConstant g :=
  (bettiDerivedImageIso f I).inv ≫ (DerivedCategory.Plus.Q (C := RationalSheaves S)).map
    (familyBettiPlusPullback a w) ≫
    (bettiDerivedImageIso g J).hom

#print axioms bettiSectionMap_familyPullback
#print axioms familyDerivedPullback

end

end MumfordUpstream.FamilyBettiPullback
