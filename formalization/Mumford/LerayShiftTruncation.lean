import Mumford.RationalLerayEdgeNaturality

/-! # Shift normalization and the degree-one Leray map -/

namespace Mumford.LerayShiftTruncation

open CategoryTheory Limits Functor Pretriangulated TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open Mumford.CurveLerayShift Mumford.CurveSheafLifting Mumford.RationalLerayEdgeNaturality

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

private abbrev D := DerivedCategory.Plus A
private abbrev t := DerivedCategory.Plus.TStructure.t (C := A)

private abbrev shiftedTriangle (K : D (A := A)) (a n : ℤ) :=
  (shiftFunctor (Triangle (D (A := A))) a).obj (((t (A := A)).triangleLTGE n).obj K)

private theorem shiftedTriangleIso_exists (K : D (A := A)) (a n k : ℤ) (h : a + k = n) :
    ∃ (e : shiftedTriangle K a n ≅ ((t (A := A)).triangleLTGE k).obj (K⟦a⟧)), e.hom.hom₂ = 𝟙 _ := by
  let T := ((t (A := A)).triangleLTGE n).obj K
  let Q := shiftedTriangle K a n
  have hT : T ∈ distTriang _ := (t (A := A)).triangleLTGE_distinguished n K
  have hQ : Q ∈ distTriang _ := Triangle.shift_distinguished T hT a
  have hL : T.obj₁.IsLE (n - 1) := by dsimp [T]; infer_instance
  have hR : T.obj₃.IsGE n := by dsimp [T]; infer_instance
  have hL' : Q.obj₁.IsLE (k - 1) := (t (A := A)).isLE_shift T.obj₁ (n - 1) a (k - 1) (by omega)
  have hR' : Q.obj₃.IsGE k := (t (A := A)).isGE_shift T.obj₃ n a k h
  exact (t (A := A)).triangle_iso_exists hQ ((t (A := A)).triangleLTGE_distinguished k (K⟦a⟧))
    (Iso.refl _) (k - 1) k hL' hR' inferInstance inferInstance

/-- The lower truncation commutes with a shift and its corresponding
change of index. The sign cancels the sign in the shifted triangle's first arrow. -/
def lowerShiftIso (K : D (A := A)) (a n k : ℤ) (h : a + k = n) :
    (((t (A := A)).truncLT n).obj K)⟦a⟧ ≅ ((t (A := A)).truncLT k).obj (K⟦a⟧) :=
  let e : (((t (A := A)).truncLT n).obj K)⟦a⟧ ≅ ((t (A := A)).truncLT k).obj (K⟦a⟧) :=
    Triangle.π₁.mapIso (Classical.choose (shiftedTriangleIso_exists K a n k h))
  { hom := a.negOnePow • e.hom
    inv := a.negOnePow • e.inv
    hom_inv_id := by
      simp only [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul,
        e.hom_inv_id]
    inv_hom_id := by
      simp only [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul,
        e.inv_hom_id] }

/-- The truncation-shift comparison intertwines the two inclusion arrows. -/
theorem lowerShiftIso_hom_ι (K : D (A := A)) (a n k : ℤ) (h : a + k = n) :
    (lowerShiftIso K a n k h).hom ≫ ((t (A := A)).truncLTι k).app (K⟦a⟧) =
      (((t (A := A)).truncLTι n).app K)⟦a⟧' := by
  let e := Classical.choose (shiftedTriangleIso_exists K a n k h)
  have hm : e.hom.hom₂ = 𝟙 _ := Classical.choose_spec (shiftedTriangleIso_exists K a n k h)
  have he := e.hom.comm₁
  rw [hm, Category.comp_id] at he
  have he' : e.hom.hom₁ ≫ ((t (A := A)).truncLTι k).app (K⟦a⟧) =
      a.negOnePow • (((t (A := A)).truncLTι n).app K)⟦a⟧' := by
    simpa [shiftedTriangle, Triangle.shiftFunctor_eq, Triangle.shiftFunctor] using he.symm
  change (a.negOnePow • e.hom.hom₁) ≫ ((t (A := A)).truncLTι k).app (K⟦a⟧) = _
  rw [Linear.units_smul_comp, he', smul_smul, Int.units_mul_self, one_smul]

private abbrev Coeff := ModuleCat.{0} ℚ

local instance (S : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology S) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Coeff := HasDerivedCategory.standard _

private abbrev DS (S : TopCat.{0}) := DerivedCategory.Plus (RationalSheaves S)
private abbrev TS (S : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)
private abbrev HS (S : TopCat.{0}) (n : ℤ) := rationalHypercohomology S n
private abbrev Hq (S : TopCat.{0}) (q : ℤ) := DerivedCategory.Plus.homologyFunctor (RationalSheaves S) q

/-- Change degree on the first Leray term by changing the coefficient
complex by the same shift. -/
def firstStepShiftIso {S : TopCat.{0}} (K : DS S) (a n k : ℤ) (h : a + k = n) :
    (HS S n).obj (((TS S).truncLT n).obj K) ≅
      (HS S k).obj (((TS S).truncLT k).obj (K⟦a⟧)) :=
  ((hypercohomologyShiftIso S a k n h).app (((TS S).truncLT n).obj K)).symm ≪≫
    (HS S k).mapIso (lowerShiftIso K a n k h)

/-- Shifting the first Leray term commutes with the natural map to the
actual total cohomology group. -/
theorem firstStepShiftIso_inclusion {S : TopCat.{0}} (K : DS S) (a n k : ℤ) (h : a + k = n) :
    (firstStepShiftIso K a n k h).hom ≫ firstStepInclusion (K⟦a⟧) k =
      firstStepInclusion K n ≫ (hypercohomologyShiftIso S a k n h).inv.app K := by
  let v := hypercohomologyShiftIso S a k n h
  let i := ((TS S).truncLTι n).app K
  let j := ((TS S).truncLTι k).app (K⟦a⟧)
  let e := lowerShiftIso K a n k h
  have he : e.hom ≫ j = i⟦a⟧' := lowerShiftIso_hom_ι K a n k h
  have hnat : (HS S n).map i ≫ v.inv.app K = v.inv.app (((TS S).truncLT n).obj K) ≫
      (HS S k).map (i⟦a⟧') := v.inv.naturality i
  change (v.inv.app _ ≫ (HS S k).map e.hom) ≫ (HS S k).map j = _
  rw [Category.assoc, ← (HS S k).map_comp, he]
  exact hnat.symm

private def sheafShiftIso {S : TopCat.{0}} (K : DS S) (a q k : ℤ) (h : a + (k + 1) = q + 1) :
    (Hq S k).obj (K⟦a⟧) ≅ (Hq S q).obj K :=
  ((DerivedCategory.Plus.homologyFunctor (RationalSheaves S) 0).shiftIso a k q (by omega)).app K

/-- The actual morphism on first cohomology of higher direct images
associated with a degree-shifted derived map. -/
def shiftedDegreeOneMap {S : TopCat.{0}} {K L : DS S} (a q k : ℤ) (h : a + (k + 1) = q + 1)
    (u : K⟦a⟧ ⟶ L) :
    rationalSheafCohomology S 1 ((Hq S q).obj K) ⟶ rationalSheafCohomology S 1 ((Hq S k).obj L) :=
  sheafCohomologyMap (sheafShiftIso K a q k h).inv 1 ≫ sheafCohomologyMap ((Hq S k).map u) 1

/-- Ordinary degree-one cohomology computes the first Leray term after
the canonical source shift. This version retains the source index q. -/
def shiftedSourceFirstStepToDegreeOne {S : TopCat.{0}} (K : DS S) (a q k : ℤ) (h : a + (k + 1) = q + 1) :
    (HS S (q + 1)).obj (((TS S).truncLT (q + 1)).obj K) ⟶ rationalSheafCohomology S 1 ((Hq S q).obj K) :=
  (firstStepShiftIso K a (q + 1) (k + 1) h).hom ≫ (firstStepToDegreeOne S k).app (K⟦a⟧) ≫
      sheafCohomologyMap (sheafShiftIso K a q k h).hom 1

/-- The shifted source comparison is an isomorphism when the two
preceding-tail cohomology groups vanish on the shifted complex. -/
theorem shiftedSourceFirstStepToDegreeOne_isIso {S : TopCat.{0}} (K : DS S) (a q k : ℤ)
    (h : a + (k + 1) = q + 1)
    (h₀ : IsZero ((HS S (k + 1)).obj
      (((TS S).truncLT k).obj (((TS S).truncLT (k + 1)).obj (K⟦a⟧)))))
    (h₁ : IsZero ((HS S (k + 2)).obj
      (((TS S).truncLT k).obj (((TS S).truncLT (k + 1)).obj (K⟦a⟧))))) :
    IsIso (shiftedSourceFirstStepToDegreeOne K a q k h) := by
  let F := DerivedCategory.Plus.singleFunctor (RationalSheaves S) 0 ⋙ HS S 1
  let e := sheafShiftIso K a q k h
  let : IsIso ((firstStepToDegreeOne S k).app (K⟦a⟧)) := firstStepToDegreeOne_isIso S k (K⟦a⟧) h₀ h₁
  change IsIso ((firstStepShiftIso K a (q + 1) (k + 1) h).hom ≫
      (firstStepToDegreeOne S k).app (K⟦a⟧) ≫ (F.mapIso e).hom)
  infer_instance

/-- On the first Leray term the degree-shifted map is the ordinary H¹
map of its derived-cohomology-sheaf morphism, under the indicated source shift. -/
theorem shiftedFirstStepToDegreeOne_natural {S : TopCat.{0}} {K L : DS S}
    (a q k : ℤ) (h : a + (k + 1) = q + 1) (u : K⟦a⟧ ⟶ L) :
    (firstStepShiftIso K a (q + 1) (k + 1) h).hom ≫
        (HS S (k + 1)).map (((TS S).truncLT (k + 1)).map u) ≫ (firstStepToDegreeOne S k).app L =
      shiftedSourceFirstStepToDegreeOne K a q k h ≫ shiftedDegreeOneMap a q k h u := by
  let c := (firstStepShiftIso K a (q + 1) (k + 1) h).hom
  let d := (firstStepToDegreeOne S k).app (K⟦a⟧)
  let e := sheafShiftIso K a q k h
  let g := sheafCohomologyMap ((Hq S k).map u) 1
  let F := DerivedCategory.Plus.singleFunctor (RationalSheaves S) 0 ⋙ HS S 1
  have hId : sheafCohomologyMap e.hom 1 ≫ sheafCohomologyMap e.inv 1 = 𝟙 _ :=
    (F.mapIso e).hom_inv_id
  have hg : sheafCohomologyMap e.hom 1 ≫ sheafCohomologyMap e.inv 1 ≫ g = g := by
    rw [← Category.assoc, hId, Category.id_comp]
  rw [firstStepToDegreeOne_natural k u]
  change c ≫ d ≫ g = (c ≫ d ≫ sheafCohomologyMap e.hom 1) ≫ sheafCohomologyMap e.inv 1 ≫ g
  simp only [Category.assoc, hg]

#print axioms firstStepShiftIso_inclusion
#print axioms shiftedSourceFirstStepToDegreeOne_isIso
#print axioms shiftedFirstStepToDegreeOne_natural

#print axioms lowerShiftIso_hom_ι

end

end Mumford.LerayShiftTruncation
