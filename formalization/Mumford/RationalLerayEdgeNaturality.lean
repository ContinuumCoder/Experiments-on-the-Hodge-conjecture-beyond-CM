import Mumford.LeraySingleLayer
import Mumford.CurveLerayShift
import Mumford.CurveSheafLifting

/-! # Naturality of the degree-one Leray comparison -/

namespace Mumford.RationalLerayEdgeNaturality

open CategoryTheory Limits Functor Pretriangulated TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport Mumford.CurveDerivedPushforward
open Mumford.CurveLerayShift Mumford.CurveSheafLifting Mumford.LeraySingleLayer

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev Coeff := ModuleCat.{0} ℚ

local instance (S : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology S) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Coeff := HasDerivedCategory.standard _

local instance (S : TopCat.{0}) : (rationalGlobalSections S).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology S) Coeff).isRightAdjoint

local instance (S : TopCat.{0}) : (rationalGlobalSections S).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance (S : TopCat.{0}) : (derivedRationalGlobalSections S).CommShift ℤ := by
  change (rationalGlobalSections S).rightDerivedFunctorPlus.CommShift ℤ
  infer_instance

local instance (S : TopCat.{0}) : (derivedRationalGlobalSections S).IsTriangulated := by
  change (rationalGlobalSections S).rightDerivedFunctorPlus.IsTriangulated
  infer_instance

local instance (S : TopCat.{0}) (n : ℤ) : (rationalHypercohomology S n).Additive := by
  unfold rationalHypercohomology derivedRationalGlobalSections
  infer_instance

private abbrev D (S : TopCat.{0}) := DerivedCategory.Plus (RationalSheaves S)
private abbrev t (S : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)
private abbrev F (S : TopCat.{0}) (q : ℤ) := (t S).truncLT (q + 1)
private abbrev H (S : TopCat.{0}) (n : ℤ) := rationalHypercohomology S n
private abbrev Hq (S : TopCat.{0}) (q : ℤ) := DerivedCategory.Plus.homologyFunctor (RationalSheaves S) q
private abbrev Single (S : TopCat.{0}) (q : ℤ) := DerivedCategory.Plus.singleFunctor (RationalSheaves S) q
private abbrev sheafCoh (S : TopCat.{0}) (n : ℤ) := Single S 0 ⋙ H S n

/-- The cohomology of a sheaf placed in a degree is naturally its
ordinary sheaf cohomology with the indicated shift. -/
def placedCohomologyIso (S : TopCat.{0}) (q n k : ℤ) (h : -q + n = k) :
    Single S q ⋙ H S n ≅ sheafCoh S k :=
  let e := (DerivedCategory.Plus.singleFunctors (RationalSheaves S)).shiftIso (-q) q 0 (by omega)
  isoWhiskerRight e.symm (H S n) ≪≫ Functor.associator _ _ _ ≪≫
    isoWhiskerLeft (Single S 0) (hypercohomologyShiftIso S (-q) n k h)

/-- The natural first-Leray-term arrow from the lower truncation to
ordinary first cohomology of its highest cohomology sheaf. -/
def firstStepToDegreeOne (S : TopCat.{0}) (q : ℤ) :
    F S q ⋙ H S (q + 1) ⟶ Hq S q ⋙ sheafCoh S 1 :=
  let Q := H S (q + 1)
  let v := (Functor.associator (Hq S q) (Single S q) Q) ≪≫
    isoWhiskerLeft (Hq S q) (placedCohomologyIso S q (q + 1) 1 (by omega))
  whiskerRight (whiskerLeft (F S q) ((t S).truncGEπ q)) Q ≫
    (isoWhiskerRight (sliceSingleIso q) Q ≪≫ v).hom

private abbrev precedingTail (S : TopCat.{0}) (q : ℤ) := F S q ⋙ (t S).truncLT q

/-- The first-Leray-term arrow is an isomorphism when the preceding
tail has the two affine hypercohomology vanishings. -/
theorem firstStepToDegreeOne_isIso (S : TopCat.{0}) (q : ℤ) (K : D S)
    (h₀ : IsZero ((H S (q + 1)).obj ((precedingTail S q).obj K)))
    (h₁ : IsZero ((H S (q + 2)).obj ((precedingTail S q).obj K))) :
    IsIso ((firstStepToDegreeOne S q).app K) := by
  let T := ((t S).triangleLTGE q).obj ((F S q).obj K)
  let Γ := derivedRationalGlobalSections S
  let B := Γ.mapTriangle.obj T
  have hB := Γ.map_distinguished _ ((t S).triangleLTGE_distinguished q ((F S q).obj K))
  let C := DerivedCategory.Plus.homologyFunctor Coeff (q + 1)
  have hv : IsZero (C.obj (B.obj₁⟦(1 : ℤ)⟧)) := h₁.of_iso
    (((DerivedCategory.Plus.homologyFunctor Coeff 0).shiftIso (1 : ℤ) (q + 1) (q + 2) (by omega)).app B.obj₁)
  have h := homology_second_isIso_of_vanish C B hB h₀ hv
  let Q := H S (q + 1)
  let v := (Functor.associator (Hq S q) (Single S q) Q) ≪≫
    isoWhiskerLeft (Hq S q) (placedCohomologyIso S q (q + 1) 1 (by omega))
  let e := isoWhiskerRight (sliceSingleIso q) Q ≪≫ v
  change IsIso (C.map B.mor₂ ≫ e.hom.app K)
  infer_instance

/-- The compact-base first Leray arrow is surjective when only the
outgoing group of its preceding tail vanishes. -/
theorem firstStepToDegreeOne_surjective (S : TopCat.{0}) (q : ℤ) (K : D S)
    (h₁ : IsZero ((H S (q + 2)).obj ((precedingTail S q).obj K))) :
    Function.Surjective ((firstStepToDegreeOne S q).app K).hom := by
  let T := ((t S).triangleLTGE q).obj ((F S q).obj K)
  let Γ := derivedRationalGlobalSections S
  let B := Γ.mapTriangle.obj T
  have hB := Γ.map_distinguished _ ((t S).triangleLTGE_distinguished q ((F S q).obj K))
  let C := DerivedCategory.Plus.homologyFunctor Coeff (q + 1)
  let L := (shortComplexOfDistTriangle B.rotate (rot_of_distTriang _ hB)).map C
  have hL := C.map_distinguished_exact B.rotate (rot_of_distTriang _ hB)
  have hz : IsZero (C.obj (B.obj₁⟦(1 : ℤ)⟧)) := h₁.of_iso
    (((DerivedCategory.Plus.homologyFunctor Coeff 0).shiftIso (1 : ℤ) (q + 1) (q + 2) (by omega)).app B.obj₁)
  have hp : Epi L.f := (L.exact_iff_epi (hz.eq_of_tgt _ _)).mp hL
  have hMor : Epi (C.map B.mor₂) := hp
  let Q := H S (q + 1)
  let v := (Functor.associator (Hq S q) (Single S q) Q) ≪≫
    isoWhiskerLeft (Hq S q) (placedCohomologyIso S q (q + 1) 1 (by omega))
  let e := isoWhiskerRight (sliceSingleIso q) Q ≪≫ v
  change Function.Surjective (C.map B.mor₂ ≫ e.hom.app K).hom
  let := hMor
  exact (ModuleCat.epi_iff_surjective _).mp inferInstance

/-- This is the functorial ordinary degree-one comparison for an actual
map of rational derived coefficient complexes. -/
theorem firstStepToDegreeOne_natural {S : TopCat.{0}} (q : ℤ) {K L : D S} (u : K ⟶ L) :
    (H S (q + 1)).map ((F S q).map u) ≫ (firstStepToDegreeOne S q).app L =
      (firstStepToDegreeOne S q).app K ≫ sheafCohomologyMap ((Hq S q).map u) 1 :=
  (firstStepToDegreeOne S q).naturality u

/-- A compact lower map to a pure layer surjects on hypercohomology
when the preceding tail vanishes in the outgoing degree and the
coefficient map has boundary kernel and cokernel. -/
theorem hypercohomology_surjective_of_pure_layer {S : TopCat.{0}} (q : ℤ) {K L : D S}
    (u : K ⟶ L) [L.IsLE q] [L.IsGE q]
    (ht : IsZero ((H S (q + 2)).obj ((precedingTail S q).obj K)))
    (hk : IsZero (rationalSheafCohomology S 2 (kernel ((Hq S q).map u))))
    (hc : IsZero (rationalSheafCohomology S 1 (cokernel ((Hq S q).map u)))) :
    Function.Surjective ((H S (q + 1)).map u).hom := by
  let U := F S q
  let J := H S (q + 1)
  let i := (t S).truncLTι (q + 1)
  let iL : U.obj L ⟶ L := i.app L
  have hi : IsIso iL := ((t S).isLE_iff_isIso_truncLTι_app q (q + 1) rfl L).mp inferInstance
  have hGE : (U.obj L).IsGE q := (t S).isGE_of_iso (asIso iL).symm q
  have hz : IsZero ((precedingTail S q).obj L) := (t S).isZero_truncLT_obj_of_isGE q (U.obj L)
  let e := (firstStepToDegreeOne S q).app L
  have he : IsIso e := firstStepToDegreeOne_isIso S q L
    ((H S (q + 1)).map_isZero hz) ((H S (q + 2)).map_isZero hz)
  have hsurj := sheafCohomologyMap_surjective_of_boundary_vanishing ((Hq S q).map u) 1 hk hc
  intro y
  obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso (J.map iL)).surjective y
  obtain ⟨v, hv⟩ := hsurj (e z)
  obtain ⟨w, hw⟩ := firstStepToDegreeOne_surjective S q K ht v
  have hnat := ConcreteCategory.congr_hom (firstStepToDegreeOne_natural q u) w
  change e (J.map (U.map u) w) =
    sheafCohomologyMap ((Hq S q).map u) 1 ((firstStepToDegreeOne S q).app K w) at hnat
  rw [show (firstStepToDegreeOne S q).app K w = v from hw, show
    sheafCohomologyMap ((Hq S q).map u) 1 v = e z from hv] at hnat
  have hz' := (ConcreteCategory.bijective_of_isIso e).injective hnat
  refine ⟨J.map (i.app K) w, ?_⟩
  have heq := congrArg J.map (i.naturality u)
  simp only [J.map_comp] at heq
  have hp := ConcreteCategory.congr_hom heq w
  change J.map (i.app L) (J.map (U.map u) w) = J.map u (J.map (i.app K) w) at hp
  rw [show J.map (U.map u) w = z from hz'] at hp
  exact hp.symm

#print axioms firstStepToDegreeOne_isIso
#print axioms firstStepToDegreeOne_surjective
#print axioms firstStepToDegreeOne_natural
#print axioms hypercohomology_surjective_of_pure_layer

end

end Mumford.RationalLerayEdgeNaturality
