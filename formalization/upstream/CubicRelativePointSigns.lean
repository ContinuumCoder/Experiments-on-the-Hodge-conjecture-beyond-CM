import MumfordUpstream.CubicSignOrientation
import MumfordUpstream.CubicRegularSigns

/-! # The deck sign commutes with the relative singular cohomology germs -/

namespace MumfordUpstream.CubicRelativePointSigns

open CategoryTheory TopologicalSpace Opposite Set
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicSignOrientation
open MumfordUpstream.CubicDivisorLocalOrientation MumfordUpstream.CubicRegularSigns
open MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev X := ambientTop
private abbrev Z := Set.range witnessInclusion
private abbrev O := ambientComplement
private abbrev C := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev e : X ⟶ X := (TopCat.isoOfHomeo (X := X) (Y := X) ambientSignHomeomorphism).hom
private abbrev hO : MapsTo e (O : Set X) (O : Set X) :=
  fun x hx => (ambientComplementSignHomeomorphism ⟨x, hx⟩).property
private abbrev W : Opens X := ⊤
private abbrev T := TopCat.of W
private abbrev P (n : ℕ) := relativeCohomologyPresheaf Q X (O : Set X) n
private abbrev F (n : ℕ) := ambientDivisorCohomologySheaf n
private abbrev U (n : ℕ) := divisorSheafificationUnit n
private abbrev H (n : ℕ) := HomologicalComplex.homologyFunctor C (.up ℕ) n

private abbrev t (n : ℕ) := (H n).mapIso (relativeCochainPresheafTopIso Q X (O : Set X))
private abbrev a (n : ℕ) := relativeSingularCohomologyMap Q e hO n
private abbrev b (n : ℕ) := (relativeSupportPresheafPullback e Z Z hO n).app (op W)

private theorem topRelative_deck_square (n : ℕ) : (t n).inv ≫ b n = a n ≫ (t n).inv := by
  let i := (Opens.inclusionTopIso X).hom
  let hi : MapsTo i (relativeOpenSubspace (O : Set X) W) (O : Set X) := fun _ hx => hx
  let j := inverseImageOpenMap e W
  let hj : MapsTo j (relativeOpenSubspace (O : Set X) ((Opens.map e).obj W))
      (relativeOpenSubspace (O : Set X) W) := fun _ hx => hO hx
  change relativeSingularCohomologyMap Q i hi n ≫ relativeSingularCohomologyMap Q j hj n =
    a n ≫ relativeSingularCohomologyMap Q i hi n
  rw [relativeSingularCohomologyMap_comp Q j i hj hi, relativeSingularCohomologyMap_comp Q i e hi hO]
  apply relativeMap_congr
  rfl

/-- Send an actual relative singular class to its section of local relative classes. -/
def globalRelativeClass (n : ℕ) : relativeSingularCohomology Q X O n ⟶ (F n).presheaf.obj (op W) :=
  (t n).inv ≫ (U n).app (op W)

/-- Deck pullback on global sections fixes the indicated normalization of relative classes. -/
theorem globalRelativeClass_deck_square (n : ℕ) :
    globalRelativeClass n ≫ (signRelativeSheafPullback n).hom.app (op W) = a n ≫ globalRelativeClass n := by
  let z := (U n).app (op W)
  let s := (signRelativeSheafPullback n).hom.app (op W)
  have h : z ≫ s = b n ≫ z := congrArg (fun k => k.app (op W)) (relativeSupportSheafPullback_unit e Z Z hO n)
  change ((t n).inv ≫ z) ≫ s = a n ≫ ((t n).inv ≫ z)
  calc
    _ = (t n).inv ≫ (z ≫ s) := Category.assoc _ _ _
    _ = (t n).inv ≫ (b n ≫ z) := congrArg ((t n).inv ≫ ·) h
    _ = ((t n).inv ≫ b n) ≫ z := (Category.assoc _ _ _).symm
    _ = (a n ≫ (t n).inv) ≫ z := congrArg (· ≫ z) (topRelative_deck_square n)
    _ = _ := Category.assoc _ _ _

private abbrev point (i : Fin 2) := compactWitnessAmbientSingularPoint i

/-- The actual germ map from the relative singular group to either singular point. -/
def compactRelativePointGerm (i : Fin 2) (n : ℕ) :
    relativeSingularCohomology Q X O n ⟶ TopCat.Presheaf.stalk (F n).presheaf (point i) :=
  globalRelativeClass n ≫ (F n).presheaf.germ W (point i) (by trivial)

private def signStalk (n : ℕ) (x : X) : TopCat.Presheaf.stalk (F n).presheaf (e x) ⟶
    TopCat.Presheaf.stalk (F n).presheaf x :=
  (TopCat.Presheaf.stalkFunctor C (e x)).map (signRelativeSheafPullback n).hom ≫
    (F n).presheaf.stalkPushforward C e x

private theorem signStalk_germ_top (n : ℕ) (x : X) :
    (F n).presheaf.germ W (e x) (by trivial) ≫ signStalk n x =
      (signRelativeSheafPullback n).hom.app (op W) ≫ (F n).presheaf.germ W x (by trivial) := by
  let F₀ := (F n).presheaf
  let u := (signRelativeSheafPullback n).hom
  let a := (TopCat.Presheaf.stalkFunctor C (e x)).map u
  let b := F₀.stalkPushforward C e x
  let γ := (TopCat.Presheaf.pushforward C e).obj F₀
  have h₁ : F₀.germ W (e x) (by trivial) ≫ a = u.app (op W) ≫ γ.germ W (e x) (by trivial) :=
    TopCat.Presheaf.stalkFunctor_map_germ W (e x) (by trivial) u
  have h₂ : γ.germ W (e x) (by trivial) ≫ b = F₀.germ W x (by trivial) :=
    TopCat.Presheaf.stalkPushforward_germ C e F₀ W x (by trivial)
  change F₀.germ W (e x) (by trivial) ≫ (a ≫ b) = u.app (op W) ≫ F₀.germ W x (by trivial)
  calc
    _ = (F₀.germ W (e x) (by trivial) ≫ a) ≫ b := (Category.assoc _ _ _).symm
    _ = (u.app (op W) ≫ γ.germ W (e x) (by trivial)) ≫ b := congrArg (· ≫ b) h₁
    _ = u.app (op W) ≫ (γ.germ W (e x) (by trivial) ≫ b) := Category.assoc _ _ _
    _ = _ := congrArg (u.app (op W) ≫ ·) h₂

private theorem germ_top_transport (n : ℕ) {x y : X} (h : x = y) :
    (F n).presheaf.germ W x (by trivial) ≫ eqToHom (congrArg (TopCat.Presheaf.stalk (F n).presheaf) h) =
      (F n).presheaf.germ W y (by trivial) := by
  subst y
  simp

/-- Pullback on the actual relative cohomology stalk at a fixed singular point. -/
def compactRelativePointDeck (i : Fin 2) (n : ℕ) : TopCat.Presheaf.stalk (F n).presheaf (point i) ⟶
    TopCat.Presheaf.stalk (F n).presheaf (point i) :=
  eqToHom (congrArg (TopCat.Presheaf.stalk (F n).presheaf) (ambientSign_fix_singularPoint i).symm) ≫
    signStalk n (point i)

/-- The actual singular relative class germ map intertwines the deck actions. -/
theorem compactRelativePointGerm_deck_square (i : Fin 2) (n : ℕ) :
    compactRelativePointGerm i n ≫ compactRelativePointDeck i n = a n ≫ compactRelativePointGerm i n := by
  let x := point i
  let K := TopCat.Presheaf.stalk (F n).presheaf
  let y := globalRelativeClass n
  let z := (F n).presheaf.germ W x (by trivial)
  let r := (F n).presheaf.germ W (e x) (by trivial)
  let q := eqToHom (congrArg K (ambientSign_fix_singularPoint i).symm)
  let b := signStalk n x
  let c := (signRelativeSheafPullback n).hom.app (op W)
  have h₀ : z ≫ q = r := germ_top_transport n (ambientSign_fix_singularPoint i).symm
  change (y ≫ z) ≫ (q ≫ b) = a n ≫ (y ≫ z)
  calc
    _ = y ≫ ((z ≫ q) ≫ b) := by simp only [Category.assoc]
    _ = y ≫ (r ≫ b) := congrArg (fun f => y ≫ (f ≫ b)) h₀
    _ = y ≫ (c ≫ z) := congrArg (y ≫ ·) (signStalk_germ_top n x)
    _ = (y ≫ c) ≫ z := (Category.assoc _ _ _).symm
    _ = (a n ≫ y) ≫ z := congrArg (· ≫ z) (globalRelativeClass_deck_square n)
    _ = _ := Category.assoc _ _ _

#print axioms globalRelativeClass_deck_square
#print axioms compactRelativePointGerm_deck_square

end

end MumfordUpstream.CubicRelativePointSigns
