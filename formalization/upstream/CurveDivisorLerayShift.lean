import Mumford.RationalLerayEdgeNaturality

/-! # Degree-two Gysin on a degree-two single layer -/

namespace MumfordUpstream.CurveDivisorLerayShift

open CategoryTheory Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.CurveLerayShift Mumford.RationalLerayEdgeNaturality

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev Q := ModuleCat.{0} ℚ
local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Q := HasDerivedCategory.standard _
local instance (S : TopCat.{0}) : (rationalGlobalSections S).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology S) Q).isRightAdjoint
local instance (S : TopCat.{0}) : (rationalGlobalSections S).Additive :=
  Functor.additive_of_preserves_binary_products _
local instance (S : TopCat.{0}) : (derivedRationalGlobalSections S).CommShift ℤ := by
  change (rationalGlobalSections S).rightDerivedFunctorPlus.CommShift ℤ
  infer_instance

private abbrev D (S : TopCat.{0}) := DerivedCategory.Plus (RationalSheaves S)
private abbrev H (S : TopCat.{0}) (n : ℤ) := rationalHypercohomology S n
private abbrev s (S : TopCat.{0}) := DerivedCategory.Plus.singleFunctors (RationalSheaves S)

/-- The single degree-four source is the degree-two source shifted by
the same amount as the divisor operation. -/
def divisorSourcePlacement {S : TopCat.{0}} (F : RationalSheaves S) :
    ((s S).functor 2).obj F⟦(-2 : ℤ)⟧ ≅ ((s S).functor 4).obj F :=
  ((s S).shiftIso (-2 : ℤ) 4 2 (by decide)).app F

/-- Both paths from the shifted single-degree source to ordinary first
cohomology agree via the native shift maps. -/
theorem divisorSourcePlacement_homology {S : TopCat.{0}} (F : RationalSheaves S) :
    (H S 5).map (divisorSourcePlacement F).hom ≫ (placedCohomologyIso S 4 5 1 (by decide)).hom.app F =
      (hypercohomologyShiftIso S (-2 : ℤ) 5 3 (by decide)).hom.app (((s S).functor 2).obj F) ≫
        (placedCohomologyIso S 2 3 1 (by decide)).hom.app F := by
  let E := derivedRationalGlobalSections S ⋙ DerivedCategory.Plus.homologyFunctor Q 0
  let J := ((s S).functor 0).obj F
  let Y := ((s S).functor 2).obj F
  let a := divisorSourcePlacement F
  let b := ((s S).shiftIso (-2 : ℤ) 2 0 (by decide)).app F
  let c := ((s S).shiftIso (-4 : ℤ) 4 0 (by decide)).app F
  let v := (shiftFunctorAdd' (D S) (-2 : ℤ) (-2 : ℤ) (-4 : ℤ) (by decide)).app J
  let p := hypercohomologyShiftIso S (-4 : ℤ) 5 1 (by decide)
  have h₀ := E.shiftIso_hom_app_comp_shiftMap b.inv (-2 : ℤ) (-4 : ℤ) (by decide)
    (5 : ℤ) (3 : ℤ) (1 : ℤ) (by decide) (by decide)
  change (hypercohomologyShiftIso S (-2 : ℤ) 5 3 (by decide)).hom.app Y ≫
      ((H S 3).map b.inv ≫ (hypercohomologyShiftIso S (-2 : ℤ) 3 1 (by decide)).hom.app J) =
    (H S 5).map (b.inv⟦(-2 : ℤ)⟧') ≫ (H S 5).map v.inv ≫ p.hom.app J at h₀
  have h₁ : c.inv = a.inv ≫ b.inv⟦(-2 : ℤ)⟧' ≫ v.inv :=
    (s S).shiftIso_add'_inv_app (-2 : ℤ) (-2 : ℤ) (-4 : ℤ) (by decide) 4 2 0 (by decide) (by decide) F
  have h₂ : a.hom ≫ c.inv = b.inv⟦(-2 : ℤ)⟧' ≫ v.inv := by
    rw [h₁, a.hom_inv_id_assoc]
  change (H S 5).map a.hom ≫ ((H S 5).map c.inv ≫ p.hom.app J) = _
  rw [← (H S 5).map_comp_assoc, h₂, (H S 5).map_comp, Category.assoc]
  exact h₀.symm

/-- Transport the degree-two divisor morphism from the selected
degree-two layer, preserving its action on actual open cohomology. -/
theorem placedDivisorAction_total {S : TopCat.{0}} (F : RationalSheaves S) {K L : D S}
    (d : ((s S).functor 2).obj F ⟶ K) (u : K⟦(-2 : ℤ)⟧ ⟶ L) :
    (placedCohomologyIso S 4 5 1 (by decide)).inv.app F ≫
      (H S 5).map ((divisorSourcePlacement F).inv ≫ d⟦(-2 : ℤ)⟧' ≫ u) =
    (placedCohomologyIso S 2 3 1 (by decide)).inv.app F ≫ (H S 3).map d ≫ shiftedCohomologyMap 2 3 u := by
  let p := (placedCohomologyIso S 2 3 1 (by decide)).app F
  let q := (placedCohomologyIso S 4 5 1 (by decide)).app F
  let e := hypercohomologyShiftIso S (-2 : ℤ) 5 3 (by decide)
  let Y := ((s S).functor 2).obj F
  let a := (H S 5).mapIso (divisorSourcePlacement F)
  let b := e.app Y
  have h₀ : a.hom ≫ q.hom = b.hom ≫ p.hom := divisorSourcePlacement_homology F
  have h₁ : q.inv ≫ a.inv = p.inv ≫ b.inv := by
    apply (cancel_epi (a.hom ≫ q.hom)).mp
    simp only [Category.assoc, q.hom_inv_id_assoc, a.hom_inv_id]
    rw [reassoc_of% h₀]
    simp only [p.hom_inv_id_assoc, b.hom_inv_id]
    rfl
  have h₂ : (H S 3).map d ≫ e.inv.app K = b.inv ≫ (H S 5).map (d⟦(-2 : ℤ)⟧') := e.inv.naturality d
  change q.inv ≫ (H S 5).map ((divisorSourcePlacement F).inv ≫ d⟦(-2 : ℤ)⟧' ≫ u) =
    p.inv ≫ (H S 3).map d ≫ e.inv.app K ≫ (H S 5).map u
  simp only [Functor.map_comp]
  change q.inv ≫ a.inv ≫ (H S 5).map (d⟦(-2 : ℤ)⟧') ≫ (H S 5).map u = _
  rw [reassoc_of% h₁, reassoc_of% h₂]

#print axioms divisorSourcePlacement_homology
#print axioms placedDivisorAction_total

end

end MumfordUpstream.CurveDivisorLerayShift
