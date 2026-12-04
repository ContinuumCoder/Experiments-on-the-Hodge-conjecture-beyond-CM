import MumfordUpstream.DivisorOrientationOverlap
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

/-! # Functorial pullback of the relative cohomology sheaf of a pair -/

namespace MumfordUpstream.RelativeSupportPullback

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set Opposite
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X

local instance rationalHasSheafify (X : TopCat.{0}) : HasSheafify (J X) C := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget C) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

variable {X Y : TopCat.{0}} (f : X ⟶ Y) (S : Set X) (T : Set Y) (hf : MapsTo f Sᶜ Tᶜ)

/-- The restriction of a continuous map to the inverse image of an open set. -/
def inverseImageOpenMap (U : Opens Y) : TopCat.of (↑((Opens.map f).obj U) : Type) ⟶ TopCat.of U :=
  TopCat.ofHom ⟨fun x => ⟨f x.val, x.property⟩,
    (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

include hf in
private theorem inverseImageOpenMap_mapsTo (U : Opens Y) :
    MapsTo (inverseImageOpenMap f U) (relativeOpenSubspace Sᶜ ((Opens.map f).obj U)) (relativeOpenSubspace Tᶜ U) :=
  fun _ hx => hf hx

/-- Equality of maps of pairs gives equality of their actual relative cohomology pullbacks. -/
theorem relativeMap_congr {A B : TopCat.{0}} {g h : A ⟶ B} (e : g = h) {U : Set A} {V : Set B}
    (hg : MapsTo g U V) (hh : MapsTo h U V) (n : ℕ) :
    relativeSingularCohomologyMap Q g hg n = relativeSingularCohomologyMap Q h hh n := by
  subst h
  rfl

private abbrev relativePresheaf (X : TopCat.{0}) (S : Set X) (n : ℕ) := relativeCohomologyPresheaf Q X Sᶜ n

/-- Actual relative cohomology, before sheafification, pulls back along maps of pairs. -/
def relativeSupportPresheafPullback (n : ℕ) : relativePresheaf Y T n ⟶
    (TopCat.Presheaf.pushforward C f).obj (relativePresheaf X S n) where
  app U := relativeSingularCohomologyMap Q (inverseImageOpenMap f U.unop) (inverseImageOpenMap_mapsTo f S T hf U.unop) n
  naturality U V m := by
    let g := inverseImageOpenMap f U.unop
    let h := inverseImageOpenMap f V.unop
    let i := (Opens.toTopCat Y).map m.unop
    let j := (Opens.toTopCat X).map ((Opens.map f).map m.unop)
    let hg := inverseImageOpenMap_mapsTo f S T hf U.unop
    let hh := inverseImageOpenMap_mapsTo f S T hf V.unop
    let hi : MapsTo i (relativeOpenSubspace Tᶜ V.unop) (relativeOpenSubspace Tᶜ U.unop) := fun _ hx => hx
    let hj : MapsTo j (relativeOpenSubspace Sᶜ ((Opens.map f).obj V.unop))
      (relativeOpenSubspace Sᶜ ((Opens.map f).obj U.unop)) := fun _ hx => hx
    change relativeSingularCohomologyMap Q i hi n ≫ relativeSingularCohomologyMap Q h hh n =
      relativeSingularCohomologyMap Q g hg n ≫ relativeSingularCohomologyMap Q j hj n
    rw [relativeSingularCohomologyMap_comp Q h i hh hi, relativeSingularCohomologyMap_comp Q j g hj hg]
    apply relativeMap_congr
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    rfl

/-- The relative cohomology presheaf, sheafified in rational modules. -/
def relativeSupportSheaf (X : TopCat.{0}) (S : Set X) (n : ℕ) : X.Sheaf C :=
  (presheafToSheaf (J X) C).obj (relativePresheaf X S n)

/-- The actual coefficient sheaf inherits the pullback along any map of pairs. -/
def relativeSupportSheafPullback (n : ℕ) : relativeSupportSheaf Y T n ⟶
    (TopCat.Sheaf.pushforward C f).obj (relativeSupportSheaf X S n) :=
  ⟨sheafifyLift (J Y) (relativeSupportPresheafPullback f S T hf n ≫
    (TopCat.Presheaf.pushforward C f).map (toSheafify (J X) (relativePresheaf X S n)))
    ((TopCat.Sheaf.pushforward C f).obj (relativeSupportSheaf X S n)).property⟩

/-- Sheaf pullback preserves the augmentation by actual relative singular cohomology. -/
theorem relativeSupportSheafPullback_unit (n : ℕ) :
    toSheafify (J Y) (relativePresheaf Y T n) ≫ (relativeSupportSheafPullback f S T hf n).hom =
      relativeSupportPresheafPullback f S T hf n ≫
        (TopCat.Presheaf.pushforward C f).map (toSheafify (J X) (relativePresheaf X S n)) :=
  toSheafify_sheafifyLift _ _ _

#print axioms relativeSupportSheafPullback_unit

end

end MumfordUpstream.RelativeSupportPullback
