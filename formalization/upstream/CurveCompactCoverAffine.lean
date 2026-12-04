import MumfordUpstream.CurveCompactCoverLift
import Mumford.RationalLerayEdgeNaturality
import Mumford.CurveAffineVanishing

/-! # Coherence of the compact-cover lift with the affine Leray isomorphism -/

namespace MumfordUpstream.CurveCompactCoverAffine

open CategoryTheory Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.CurveLerayShift Mumford.RationalLerayEdgeNaturality Mumford.CurveAffineVanishing
open MumfordUpstream.CurveParabolicLerayShift MumfordUpstream.RationalDirectImageOpenBaseChange

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000

private abbrev Coeff := ModuleCat.{0} ℚ

local instance (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Coeff := HasDerivedCategory.standard _

local instance (X : TopCat.{0}) : (rationalGlobalSections X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Coeff).isRightAdjoint
local instance (X : TopCat.{0}) : (rationalGlobalSections X).Additive := Functor.additive_of_preserves_binary_products _
local instance (X : TopCat.{0}) : (derivedRationalGlobalSections X).CommShift ℤ := by
  change (rationalGlobalSections X).rightDerivedFunctorPlus.CommShift ℤ
  infer_instance
local instance {X Y : TopCat.{0}} (f : X ⟶ Y) : (rationalSheafPushforward f).Additive where
  map_add := by intros; rfl

private abbrev D (S : TopCat.{0}) := DerivedCategory.Plus (RationalSheaves S)
private abbrev H (S : TopCat.{0}) (n : ℤ) := rationalHypercohomology S n
private abbrev SF (S : TopCat.{0}) := DerivedCategory.Plus.singleFunctors (RationalSheaves S)
private abbrev t (S : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)
private abbrev K {S : TopCat.{0}} (n : ℤ) (L : RationalSheaves S) := ((SF S).functor n).obj L

private theorem singleInverse_shift (S : TopCat.{0}) (q : ℤ) (L : RationalSheaves S) :
    let neg := ((SF S).shiftIso (-q) q 0 (by omega)).app L
    let pos := ((SF S).shiftIso q 0 q (by omega)).app L
    neg.inv⟦q⟧' ≫ (shiftFunctorCompIsoId (D S) (-q) q (by omega)).hom.app (K 0 L) = pos.hom := by
  let A := K 0 L
  let neg := ((SF S).shiftIso (-q) q 0 (by omega)).app L
  let pos := ((SF S).shiftIso q 0 q (by omega)).app L
  let e := (shiftFunctorAdd' (D S) (-q) q (0 : ℤ) (by omega)).app A
  let z := (shiftFunctorZero (D S) ℤ).hom.app A
  let J := shiftFunctor (D S) q
  have h : z = e.hom ≫ J.map neg.hom ≫ pos.hom := by
    have hs := (SF S).shiftIso_add'_hom_app q (-q) 0 (by omega) 0 q 0 (by omega) (by omega) L
    rw [SingleFunctors.shiftIso_zero_hom_app] at hs
    exact hs
  change J.map neg.inv ≫ (e.inv ≫ z) = pos.hom
  rw [h, e.inv_hom_id_assoc, ← J.map_comp_assoc, neg.inv_hom_id, J.map_id, Category.id_comp]

/-- The compact-base construction gives the same degree shift as the
standard single-sheaf comparison used in the affine Leray calculation. -/
theorem parabolicLayerCohomologyShiftIso_eq_placed {S B : TopCat.{0}} (j : S ⟶ B) (q : ℤ)
    (L : RationalSheaves S) : (parabolicLayerCohomologyShiftIso j q L).hom =
      (placedCohomologyIso S q (q + 1) 1 (by omega)).hom.app L := by
  let M := K q L
  let N := K 0 L
  let a := ((SF S).shiftIso (-q) q 0 (by omega)).app L
  let b := ((SF S).shiftIso q 0 q (by omega)).app L
  let u := (hypercohomologyShiftIso S q 1 (q + 1) rfl).app M
  let v := (hypercohomologyShiftIso S (-q) (q + 1) 1 (by omega)).app N
  let F := derivedRationalGlobalSections S ⋙ DerivedCategory.Plus.homologyFunctor Coeff 0
  let H₁ := H S 1
  let Hn := H S (q + 1)
  have h := F.shiftIso_hom_app_comp_shiftMap_of_add_eq_zero a.inv q (by omega) (q + 1) 1 (by omega)
  change u.hom ≫ (Hn.map a.inv ≫ v.hom) = H₁.map (a.inv⟦q⟧' ≫
    (shiftFunctorCompIsoId (D S) (-q) q (by omega)).hom.app N) at h
  rw [singleInverse_shift S q L] at h
  rw [parabolicLayerCohomologyShiftIso_hom]
  change u.inv ≫ H₁.map b.hom = (placedCohomologyIso S q (q + 1) 1 (by omega)).hom.app L
  apply (cancel_epi u.hom).mp
  rw [u.hom_inv_id_assoc, ← h]
  congr 1

private abbrev opTop {X : TopCat.{0}} (U : Opens X) := (Opens.toTopCat X).obj U

/-- The exact affine first-Leray comparison used by the compact-cover lift
is the previously defined natural degree-one arrow. -/
theorem coverLiftDegreeOne_eq_firstStep {X B : TopCat.{0}} (f : X ⟶ B) (V : Opens B) :
    (H (opTop V) 5).map (openLerayLayerFour f V) ≫
      (parabolicLayerCohomologyShiftIso V.inclusion' 4 (directImageSheafFour (restrictedMap f V))).hom =
      (firstStepToDegreeOne (opTop V) 4).app (directImageConstant (restrictedMap f V)) := by
  rw [parabolicLayerCohomologyShiftIso_eq_placed]
  let P := directImageConstant (restrictedMap f V)
  let F := H (opTop V) 5
  let a := ((t (opTop V)).truncGEπ 4).app (((t (opTop V)).truncLE 4).obj P)
  let b := (Mumford.LeraySingleLayer.sliceSingleIso 4).hom.app P
  let c := (placedCohomologyIso (opTop V) 4 5 1 (by decide)).hom.app (directImageSheafFour (restrictedMap f V))
  change F.map (a ≫ b) ≫ c = _
  rw [F.map_comp]
  simp only [firstStepToDegreeOne, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Category.assoc, Category.id_comp]
  rfl

/-- Over the affine base, the degree-one map in the compact-curve lift
is invertible under the higher-cohomology vanishings of the lower local systems. -/
theorem coverLiftDegreeOne_isIso_of_affine {X B : TopCat.{0}} (f : X ⟶ B) (V : Opens B)
    (h : ∀ (q : ℕ), q ≤ 3 → ∀ (p : ℤ), 2 ≤ p →
      IsZero (rationalSheafCohomology (opTop V) p
        ((DerivedCategory.Plus.homologyFunctor (RationalSheaves (opTop V)) (q : ℤ)).obj
          (directImageConstant (restrictedMap f V))))) :
    IsIso ((H (opTop V) 5).map (openLerayLayerFour f V) ≫
      (parabolicLayerCohomologyShiftIso V.inclusion' 4 (directImageSheafFour (restrictedMap f V))).hom) := by
  let g := restrictedMap f V
  obtain ⟨h₀, h₁⟩ := lowerTail_isZero_of_dimensionOne g h
  rw [coverLiftDegreeOne_eq_firstStep]
  exact firstStepToDegreeOne_isIso (opTop V) 4 (directImageConstant g) h₀ h₁

#print axioms parabolicLayerCohomologyShiftIso_eq_placed
#print axioms coverLiftDegreeOne_isIso_of_affine

end

end MumfordUpstream.CurveCompactCoverAffine
