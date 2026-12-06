import MumfordUpstream.RelativeSupportPullback
import OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport

/-! The global relative singular class and its point germs commute with
pullback along a continuous self-map of the pair. -/

namespace MumfordUpstream.RelativeSupportPullback

open CategoryTheory TopologicalSpace Opposite Set
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev topOpen (X : TopCat.{0}) : Opens X := ⊤
private abbrev P (X : TopCat.{0}) (Z : Set X) (n : ℕ) := relativeCohomologyPresheaf Q X Zᶜ n
private abbrev F (X : TopCat.{0}) (Z : Set X) (n : ℕ) := (relativeSupportSheaf X Z n).presheaf
private abbrev u (X : TopCat.{0}) (Z : Set X) (n : ℕ) := toSheafify (Opens.grothendieckTopology X) (P X Z n)
private abbrev t (X : TopCat.{0}) (Z : Set X) (n : ℕ) :=
  (HomologicalComplex.homologyFunctor C (.up ℕ) n).mapIso (relativeCochainPresheafTopIso Q X Zᶜ)

def relativeClassToSections (X : TopCat.{0}) (Z : Set X) (n : ℕ) :
    relativeSingularCohomology Q X Zᶜ n ⟶ (F X Z n).obj (op (topOpen X)) :=
  (t X Z n).inv ≫ (u X Z n).app (op (topOpen X))

def relativeClassToPointGerm (X : TopCat.{0}) (Z : Set X) (n : ℕ) (x : X) :
    relativeSingularCohomology Q X Zᶜ n ⟶ (F X Z n).stalk x :=
  relativeClassToSections X Z n ≫ (F X Z n).germ (topOpen X) x (by trivial)

variable {X : TopCat.{0}} (e : X ⟶ X) (Z : Set X) (hZ : MapsTo e Zᶜ Zᶜ)

private abbrev pullbackPresheaf (n : ℕ) := (relativeSupportPresheafPullback e Z Z hZ n).app (op (topOpen X))
private abbrev pullbackSheaf (n : ℕ) := (relativeSupportSheafPullback e Z Z hZ n).hom.app (op (topOpen X))

private theorem topRelative_pullback_square (n : ℕ) :
    (t X Z n).inv ≫ pullbackPresheaf e Z hZ n = relativeSingularCohomologyMap Q e hZ n ≫ (t X Z n).inv := by
  let i := (Opens.inclusionTopIso X).hom
  let hi : MapsTo i (relativeOpenSubspace Zᶜ (topOpen X)) Zᶜ := fun _ hx => hx
  let j := inverseImageOpenMap e (topOpen X)
  let hj : MapsTo j (relativeOpenSubspace Zᶜ ((Opens.map e).obj (topOpen X)))
      (relativeOpenSubspace Zᶜ (topOpen X)) := fun _ hx => hZ hx
  change relativeSingularCohomologyMap Q i hi n ≫ relativeSingularCohomologyMap Q j hj n =
    relativeSingularCohomologyMap Q e hZ n ≫ relativeSingularCohomologyMap Q i hi n
  rw [relativeSingularCohomologyMap_comp Q j i hj hi, relativeSingularCohomologyMap_comp Q i e hi hZ]
  apply relativeMap_congr
  rfl

theorem relativeClassToSections_pullback (n : ℕ) :
    relativeClassToSections X Z n ≫ pullbackSheaf e Z hZ n =
      relativeSingularCohomologyMap Q e hZ n ≫ relativeClassToSections X Z n := by
  let z := (u X Z n).app (op (topOpen X))
  have h : z ≫ pullbackSheaf e Z hZ n = pullbackPresheaf e Z hZ n ≫ z :=
    congrArg (fun f => f.app (op (topOpen X))) (relativeSupportSheafPullback_unit e Z Z hZ n)
  change ((t X Z n).inv ≫ z) ≫ _ = _ ≫ ((t X Z n).inv ≫ z)
  rw [Category.assoc, h, ← Category.assoc, topRelative_pullback_square, Category.assoc]

def relativePointPullback (n : ℕ) (x : X) : (F X Z n).stalk (e x) ⟶ (F X Z n).stalk x :=
  (TopCat.Presheaf.stalkFunctor C (e x)).map (relativeSupportSheafPullback e Z Z hZ n).hom ≫
    (F X Z n).stalkPushforward C e x

theorem relativeClassToPointGerm_pullback (n : ℕ) (x : X) :
    relativeClassToPointGerm X Z n (e x) ≫ relativePointPullback e Z hZ n x =
      relativeSingularCohomologyMap Q e hZ n ≫ relativeClassToPointGerm X Z n x := by
  let F₀ := F X Z n
  let u₀ := (relativeSupportSheafPullback e Z Z hZ n).hom
  let a := (TopCat.Presheaf.stalkFunctor C (e x)).map u₀
  let b := F₀.stalkPushforward C e x
  let γ := (TopCat.Presheaf.pushforward C e).obj F₀
  have h₁ : F₀.germ (topOpen X) (e x) (by trivial) ≫ a =
      u₀.app (op (topOpen X)) ≫ γ.germ (topOpen X) (e x) (by trivial) :=
    TopCat.Presheaf.stalkFunctor_map_germ (topOpen X) (e x) (by trivial) u₀
  have h₂ : γ.germ (topOpen X) (e x) (by trivial) ≫ b = F₀.germ (topOpen X) x (by trivial) :=
    TopCat.Presheaf.stalkPushforward_germ C e F₀ (topOpen X) x (by trivial)
  change (relativeClassToSections X Z n ≫ F₀.germ (topOpen X) (e x) (by trivial)) ≫ (a ≫ b) = _
  rw [Category.assoc, ← Category.assoc (F₀.germ (topOpen X) (e x) (by trivial)) a b, h₁,
    Category.assoc, h₂, ← Category.assoc, relativeClassToSections_pullback]
  exact Category.assoc _ _ _

#print axioms relativeClassToPointGerm_pullback

end

end MumfordUpstream.RelativeSupportPullback
