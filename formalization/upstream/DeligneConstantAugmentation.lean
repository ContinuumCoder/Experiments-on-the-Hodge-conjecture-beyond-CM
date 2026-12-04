import MumfordUpstream.RationalDerivedConstantRectangle
import Mumford.DeligneIntersectionBoundary

/-! # The ambient constant augmentation of the actual Deligne truncation -/

namespace MumfordUpstream.DeligneConstantAugmentation

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open MumfordUpstream.RationalDerivedConstantRectangle

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

local instance rationalHasDerived (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) :=
  HasDerivedCategory.standard _

variable {U X : TopCat.{0}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j)
  (d : ℕ)

private abbrev t := DerivedCategory.Plus.TStructure.t (C := RationalSheaves X)
private abbrev a (d : ℕ) := (d : ℤ) - 1
private abbrev L := constantRationalComplex X
private abbrev C := untruncatedDeligneComplex j

private theorem constant_in_range (hd : 1 ≤ d) : (L (X := X)).IsLE (a d) := by
  have h0 : (L (X := X)).IsLE 0 := by
    change ((DerivedCategory.Plus.singleFunctor (RationalSheaves X) 0).obj (constantRationalSheaf X)).IsLE 0
    infer_instance
  exact t.isLE_of_le _ 0 _ (by change 0 ≤ (d : ℤ) - 1; omega)

/-- The genuine derived restriction of the ambient constants factors through
the lower Deligne truncation. -/
def deligneConstantAugmentation (hd : 1 ≤ d) : L ⟶ deligneComplex j hj d := by
  let : (L (X := X)).IsLE (a d) := constant_in_range d hd
  exact inv ((t.truncLEι (a d)).app L) ≫ (t.truncLE (a d)).map (derivedConstantRestriction j)

/-- The augmentation is the usual constant restriction after inclusion of
the Deligne truncation into the derived direct image. -/
theorem deligneConstantAugmentation_comp (hd : 1 ≤ d) :
    deligneConstantAugmentation j hj d hd ≫ (t.truncLEι (a d)).app (C j) =
      derivedConstantRestriction j := by
  let : (L (X := X)).IsLE (a d) := constant_in_range d hd
  unfold deligneConstantAugmentation
  rw [Category.assoc, (t.truncLEι (a d)).naturality (derivedConstantRestriction j), IsIso.inv_hom_id_assoc]
  rfl

variable (u : U ≅ U) (e : X ≅ X) (comm : j ≫ e.hom = u.hom ≫ j)

private abbrev P := derivedRationalPushforward e.hom
private abbrev D := deligneComplex j hj d

private theorem deck_inclusion_square :
    (deligneComplexHomeomorphismIso j j hj hj u e comm d).hom ≫ (t.truncLEι (a d)).app (C j) =
      (P e).map ((t.truncLEι (a d)).app (C j)) ≫
        (untruncatedDeligneComplexHomeomorphismIso j j u e comm).hom := by
  let s := (derivedRationalPushforwardTruncLEIso e (C j) (a d)).hom
  let n := (untruncatedDeligneComplexHomeomorphismIso j j u e comm).hom
  change (s ≫ (t.truncLE (a d)).map n) ≫ (t.truncLEι (a d)).app (C j) = _
  rw [Category.assoc, (t.truncLEι (a d)).naturality n, ← Category.assoc]
  exact congrArg (· ≫ n) (derivedRationalPushforwardTruncLEIso_hom_comp_ι e (C j) (a d))

/-- The intrinsic Deligne deck action preserves the augmentation by the
ambient constants. -/
theorem deligneConstantAugmentation_deck (hd : 1 ≤ d) :
    (derivedRationalPushforwardConstantIso e).inv ≫
      (P e).map (deligneConstantAugmentation j hj d hd) ≫
      (deligneComplexHomeomorphismIso j j hj hj u e comm d).hom =
    deligneConstantAugmentation j hj d hd := by
  let : (L (X := X)).IsLE (a d) := constant_in_range d hd
  apply t.to_truncLE_obj_ext
  let p := deligneConstantAugmentation j hj d hd
  let q := (derivedRationalPushforwardConstantIso e).inv
  let δ := (deligneComplexHomeomorphismIso j j hj hj u e comm d).hom
  let ι := (t.truncLEι (a d)).app (C j)
  let s := (untruncatedDeligneComplexHomeomorphismIso j j u e comm).hom
  let R := derivedRationalPushforward j
  let ce := derivedRationalPushforwardConstantIso u
  let h := (derivedRationalPushforwardSquareIso j j u e comm).hom.app (constantRationalComplex U)
  have hs : q ≫ (P e).map (derivedConstantRestriction j) ≫ h =
      derivedConstantRestriction j ≫ R.map ce.inv := derivedConstantRestriction_rectangle j u e comm
  have hι : p ≫ ι = derivedConstantRestriction j := deligneConstantAugmentation_comp j hj d hd
  change (q ≫ (P e).map p ≫ δ) ≫ ι = p ≫ ι
  calc
    _ = q ≫ (P e).map p ≫ (δ ≫ ι) := by simp only [Category.assoc]
    _ = q ≫ (P e).map (p ≫ ι) ≫ s := by
      rw [deck_inclusion_square j hj d u e comm, (P e).map_comp]
      simp only [Category.assoc]
      rfl
    _ = (q ≫ (P e).map (derivedConstantRestriction j) ≫ h) ≫ R.map ce.hom := by
      rw [hι]
      change q ≫ (P e).map (derivedConstantRestriction j) ≫ (h ≫ R.map ce.hom) = _
      simp only [Category.assoc]
    _ = derivedConstantRestriction j ≫ R.map (ce.inv ≫ ce.hom) := by
      rw [hs, R.map_comp]
      simp only [Category.assoc]
    _ = p ≫ ι := by rw [Iso.inv_hom_id, R.map_id, Category.comp_id, hι]

#print axioms deligneConstantAugmentation_deck

end

end MumfordUpstream.DeligneConstantAugmentation
