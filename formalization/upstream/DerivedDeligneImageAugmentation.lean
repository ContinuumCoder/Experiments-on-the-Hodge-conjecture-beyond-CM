import MumfordUpstream.DeligneConstantAugmentation

/-! # The geometric ambient constant map to a direct image of the Deligne complex -/

namespace MumfordUpstream.DerivedDeligneImageAugmentation

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open MumfordUpstream.DeligneConstantAugmentation MumfordUpstream.RationalDerivedConstantRectangle

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

local instance rationalHasDerived (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) :=
  HasDerivedCategory.standard _

variable {U X Y : TopCat.{0}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j)
  (f : X ⟶ Y) (d : ℕ)

private abbrev R := derivedRationalPushforward f
private abbrev D := deligneComplex j hj d

/-- The ambient constant map to the derived direct image of the intrinsic
Deligne complex, given by the two genuine restriction maps. -/
def deligneImageConstantAugmentation (hd : 1 ≤ d) :
    constantRationalComplex Y ⟶ (R f).obj (D j hj d) :=
  derivedConstantRestriction f ≫ (R f).map (deligneConstantAugmentation j hj d hd)

variable (u : U ≅ U) (e : X ≅ X) (g : Y ≅ Y)
  (h : j ≫ e.hom = u.hom ≫ j) (k : f ≫ g.hom = e.hom ≫ f)

private abbrev P := derivedRationalPushforward g.hom
private abbrev E := derivedRationalPushforward e.hom
private abbrev σ := derivedRationalPushforwardSquareIso f f e g k
private abbrev ρ := deligneComplexHomeomorphismIso j j hj hj u e h d

/-- The geometric topological action on the image of the intrinsic Deligne complex. -/
def deligneImageHomeomorphismIso :
    (P g).obj ((R f).obj (D j hj d)) ≅ (R f).obj (D j hj d) :=
  (σ f e g k).app (D j hj d) ≪≫ (R f).mapIso (ρ j hj d u e h)

/-- The ambient constant augmentation is equivariant for the genuine
topological actions on the direct image of the actual Deligne complex. -/
theorem deligneImageConstantAugmentation_deck (hd : 1 ≤ d) :
    (derivedRationalPushforwardConstantIso g).inv ≫
      (P g).map (deligneImageConstantAugmentation j hj f d hd) ≫
      (deligneImageHomeomorphismIso j hj f d u e g h k).hom =
    deligneImageConstantAugmentation j hj f d hd := by
  let a := derivedConstantRestriction f
  let b := deligneConstantAugmentation j hj d hd
  let c := (derivedRationalPushforwardConstantIso g).inv
  let p := (derivedRationalPushforwardConstantIso e).inv
  let l := (ρ j hj d u e h).hom
  let r := (σ f e g k).hom
  let m := r.app (constantRationalComplex X)
  let n := r.app (D j hj d)
  have hb : (P g).map ((R f).map b) ≫ n = m ≫ (R f).map ((E e).map b) := r.naturality b
  have hc : c ≫ (P g).map a ≫ m = a ≫ (R f).map p :=
    derivedConstantRestriction_rectangle f e g k
  have hd₁ : p ≫ (E e).map b ≫ l = b := deligneConstantAugmentation_deck j hj d u e h hd
  change c ≫ (P g).map (a ≫ (R f).map b) ≫ (n ≫ (R f).map l) = a ≫ (R f).map b
  calc
    _ = c ≫ (P g).map a ≫ ((P g).map ((R f).map b) ≫ n) ≫ (R f).map l := by
      rw [(P g).map_comp]
      simp only [Category.assoc]
    _ = (c ≫ (P g).map a ≫ m) ≫ (R f).map ((E e).map b) ≫ (R f).map l := by
      rw [hb]
      simp only [Category.assoc]
    _ = a ≫ (R f).map (p ≫ (E e).map b ≫ l) := by
      rw [hc]
      simp only [(R f).map_comp, Category.assoc]
    _ = _ := by rw [hd₁]

#print axioms deligneImageConstantAugmentation_deck

end

end MumfordUpstream.DerivedDeligneImageAugmentation
