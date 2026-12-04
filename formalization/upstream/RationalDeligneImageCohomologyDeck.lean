import MumfordUpstream.DerivedDeligneImageAugmentation
import MumfordUpstream.DerivedSingleTransportCohomology

/-! # The Deligne augmentation in cohomology under the actual deck pullback -/

namespace MumfordUpstream.RationalDeligneImageCohomologyDeck

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport Mumford.SingleDegreeNormalization
open MumfordUpstream.DerivedDeligneImageAugmentation
open MumfordUpstream.DerivedExactCohomologyFunctor MumfordUpstream.DerivedSingleTransportCohomology

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

local instance rationalHasDerived (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) :=
  HasDerivedCategory.standard _
local instance pushforwardAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (rationalSheafPushforward f).Additive where map_add := by intros; apply Sheaf.hom_ext; rfl
local instance pushforwardEquivalence {X Y : TopCat.{0}} (e : X ≅ Y) :
    (rationalSheafPushforward e.hom).IsEquivalence :=
  (rationalSheafPushforwardEquivalence e).isEquivalence_functor

private abbrev H (X : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (RationalSheaves X) 0

variable {U X Y : TopCat.{0}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j)
  (f : X ⟶ Y) (d : ℕ)

private abbrev I := (derivedRationalPushforward f).obj (deligneComplex j hj d)
private abbrev A (Y : TopCat.{0}) := constantRationalSheaf Y
private abbrev S (Y : TopCat.{0}) := singleCohomologyIso (RationalSheaves Y) 0
private abbrev M (Y : TopCat.{0}) := constantRationalComplex Y

/-- The actual Deligne augmentation as a map from ambient constants to the
lowest cohomology sheaf of the derived direct image. -/
def deligneImageAugmentationH0 (hd : 1 ≤ d) : A Y ⟶ (H Y).obj (I j hj f d) :=
  (S Y).inv.app (A Y) ≫ (H Y).map (deligneImageConstantAugmentation j hj f d hd)

variable (u : U ≅ U) (e : X ≅ X) (g : Y ≅ Y)
  (h : j ≫ e.hom = u.hom ≫ j) (k : f ≫ g.hom = e.hom ≫ f)

private abbrev F := rationalSheafPushforward g.hom
private abbrev R := derivedRationalPushforward g.hom
private abbrev N := derivedExactCohomologyNatIso (F g) 0
private abbrev δ := deligneImageHomeomorphismIso j hj f d u e g h k

/-- The degree-zero sheaf pullback obtained from the actual geometric action
on the Deligne complex and exact homeomorphic pushforward. -/
def deligneImageCohomologyDeck : (H Y).obj (I j hj f d) ⟶ (F g).obj ((H Y).obj (I j hj f d)) :=
  (H Y).map (δ j hj f d u e g h k).inv ≫ (N g).hom.app (I j hj f d)

/-- Exact cohomology identifies the geometric derived constant pullback with
pullback of the underlying constant sheaf. -/
theorem constantDerivedDeck_normalized :
    (S Y).inv.app (A Y) ≫
      (H Y).map (derivedRationalPushforwardConstantIso g).inv ≫ (N g).hom.app (M Y) =
    constantSheafRestriction g.hom ≫ (F g).map ((S Y).inv.app (A Y)) := by
  let b := (S Y).app (A Y)
  let c := derivedRationalPushforwardConstantIso g
  let a := rationalSheafPushforwardConstantIso g
  let t := (N g).app (M Y)
  let H₀ := H Y
  have hs : H₀.map c.hom ≫ b.hom = t.hom ≫ (F g).map b.hom ≫ a.hom :=
    rightDerivedSingleTransport_cohomology (F g) a 0
  let p := (F g).mapIso b ≪≫ a
  have hp : H₀.map c.hom ≫ b.hom = t.hom ≫ p.hom := hs
  apply (cancel_mono p.hom).mp
  change (b.inv ≫ H₀.map c.inv ≫ t.hom) ≫ p.hom = p.inv ≫ p.hom
  calc
    _ = b.inv ≫ H₀.map c.inv ≫ (t.hom ≫ p.hom) := by simp only [Category.assoc]
    _ = b.inv ≫ H₀.map c.inv ≫ H₀.map c.hom ≫ b.hom := by rw [← hp]
    _ = _ := by simp only [Iso.map_inv_hom_id_assoc, Iso.inv_hom_id]; rfl

/-- The actual degree-zero Deligne augmentation intertwines the geometric
pullback with pullback of the ambient rational constants. -/
theorem deligneImageAugmentationH0_deck (hd : 1 ≤ d) :
    deligneImageAugmentationH0 j hj f d hd ≫ deligneImageCohomologyDeck j hj f d u e g h k =
      constantSheafRestriction g.hom ≫ (F g).map (deligneImageAugmentationH0 j hj f d hd) := by
  let a := deligneImageConstantAugmentation j hj f d hd
  let q := (S Y).inv.app (A Y)
  let s := (derivedRationalPushforwardConstantIso g).inv
  let v := δ j hj f d u e g h k
  let N₀ := (N g).hom.app (M Y)
  let N₁ := (N g).hom.app (I j hj f d)
  let H₀ := H Y
  have hu : s ≫ (R g).map a ≫ v.hom = a :=
    deligneImageConstantAugmentation_deck j hj f d u e g h k hd
  have hv : a ≫ v.inv = s ≫ (R g).map a :=
    (Iso.comp_inv_eq v).mpr (hu.symm.trans (Category.assoc _ _ _).symm)
  have hn : H₀.map ((R g).map a) ≫ N₁ = N₀ ≫ (F g).map (H₀.map a) := (N g).hom.naturality a
  have hq : q ≫ H₀.map s ≫ N₀ = constantSheafRestriction g.hom ≫ (F g).map q :=
    constantDerivedDeck_normalized g
  change (q ≫ H₀.map a) ≫ (H₀.map v.inv ≫ N₁) =
    constantSheafRestriction g.hom ≫ (F g).map (q ≫ H₀.map a)
  calc
    _ = q ≫ H₀.map (a ≫ v.inv) ≫ N₁ := by
      rw [H₀.map_comp]
      simp only [Category.assoc]
    _ = q ≫ H₀.map s ≫ (H₀.map ((R g).map a) ≫ N₁) := by
      rw [hv, H₀.map_comp]
      simp only [Category.assoc]
    _ = (q ≫ H₀.map s ≫ N₀) ≫ (F g).map (H₀.map a) := by
      rw [hn]
      simp only [Category.assoc]
    _ = _ := by rw [hq, (F g).map_comp, Category.assoc]

#print axioms deligneImageAugmentationH0_deck

end

end MumfordUpstream.RationalDeligneImageCohomologyDeck
