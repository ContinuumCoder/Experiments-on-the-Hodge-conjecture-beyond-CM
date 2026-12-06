import Mumford.CurveFiniteSupportSheaf
import Mumford.RationalLerayEdgeNaturality
import MumfordUpstream.CurveCompactParabolicLeray
import MumfordUpstream.CurveCompactCoverAffine
import MumfordUpstream.DerivedRestrictionTruncation
import MumfordUpstream.DerivedExactCohomologyFunctor

/-! # Compact Leray lifting at a finite boundary -/

namespace MumfordUpstream.CurveCompactBoundaryLift

open CategoryTheory CategoryTheory.Functor Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.CurveFiniteSupportSheaf Mumford.CurveSheafLifting Mumford.RationalLerayEdgeNaturality
open Mumford.LeraySingleLayer Mumford.CurveLerayShift
open MumfordUpstream.CurveCompactParabolicLeray
open MumfordUpstream.CurveCompactCoverAffine MumfordUpstream.CurveCoverCompactImage
open MumfordUpstream.CurveParabolicLerayShift
open MumfordUpstream.DerivedRestrictionAdjunction MumfordUpstream.DerivedRestrictionTruncation
open MumfordUpstream.DerivedExactCohomologyFunctor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private abbrev Q := ModuleCat.{0} ℚ

local instance (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) Q := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Q) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)
local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Q := HasDerivedCategory.standard _
local instance {S B : TopCat.{0}} (j : S ⟶ B) : (rationalSheafPushforward j).Additive where map_add := rfl

private abbrev D (X : TopCat.{0}) := DerivedCategory.Plus (RationalSheaves X)
private abbrev H (X : TopCat.{0}) (n : ℤ) := rationalHypercohomology X n
private abbrev h (X : TopCat.{0}) (n : ℤ) := DerivedCategory.Plus.homologyFunctor (RationalSheaves X) n
private abbrev t (X : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves X)
private abbrev low {X : TopCat.{0}} (q : ℤ) (P : D X) := ((t X).truncLE q).obj P
private abbrev J (S : TopCat.{0}) (q : ℤ) (F : RationalSheaves S) :=
  (DerivedCategory.Plus.singleFunctor (RationalSheaves S) q).obj F
private abbrev stalk {X : TopCat.{0}} (x : X) := TopCat.Sheaf.forget Q X ⋙ TopCat.Presheaf.stalkFunctor Q x

variable {S B : TopCat.{0}} (j : S ⟶ B)
  (G : RationalSheaves B ⥤ RationalSheaves S) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (adj : G ⊣ rationalSheafPushforward j)

/-- The canonical compact-to-parabolic map restricts to the chosen open
layer map via the canonical identifications. -/
theorem compactLowerToParabolic_on_open (q : ℤ) {P : D B} {K M : D S} [M.IsLE q]
    (ha : IsIso adj.counit) (e : G.rightDerivedFunctorPlus.obj P ≅ K) (layer : low q K ⟶ M) :
    G.rightDerivedFunctorPlus.map (compactLowerToParabolic j G adj q e layer) ≫
      (restrictLowerDerivedImageIso G (rationalSheafPushforward j) adj ha q M).hom =
      (restrictionOfLowerIso G q e).hom ≫ layer := by
  let RG := G.rightDerivedFunctorPlus
  let Rj := derivedRationalPushforward j
  let A := exactLeftDerivedAdjunction G (rationalSheafPushforward j) adj
  let v := (restrictionOfLowerIso G q e).hom ≫ layer
  let m := A.homEquiv (low q P) M v
  let i := ((t B).truncLEι q).app (Rj.obj M)
  let b := compactLowerToParabolic j G adj q e layer
  have hb : b ≫ i = m := (t B).liftTruncLE_ι _ _
  rw [restrictLowerDerivedImageIso_hom G (rationalSheafPushforward j) adj ha q M]
  change RG.map b ≫ RG.map i ≫ A.counit.app M = v
  rw [← RG.map_comp_assoc, hb]
  have hc : (A.homEquiv (low q P) M).symm m = RG.map m ≫ A.counit.app M :=
    A.homEquiv_counit (low q P) M m
  exact hc.symm.trans ((A.homEquiv (low q P) M).symm_apply_apply v)

/-- If the layer is the degree-q slice, restriction of the compact
coefficient map is invertible on the open base. -/
theorem compactLowerToParabolic_coefficient_open_isIso (q : ℤ) {P : D B} {K M : D S} [M.IsLE q]
    (ha : IsIso adj.counit) (e : G.rightDerivedFunctorPlus.obj P ≅ K)
    (layer : low q K ⟶ M) (hLayer : IsIso ((h S q).map layer)) :
    IsIso (G.map ((h B q).map (compactLowerToParabolic j G adj q e layer))) := by
  let b := compactLowerToParabolic j G adj q e layer
  let eT := restrictLowerDerivedImageIso G (rationalSheafPushforward j) adj ha q M
  let eK := restrictionOfLowerIso G q e
  let F := h S q
  have hr : F.map (G.rightDerivedFunctorPlus.map b) ≫ F.map eT.hom =
      F.map eK.hom ≫ F.map layer := by
    rw [← F.map_comp, ← F.map_comp, compactLowerToParabolic_on_open j G adj q ha e layer]
  have hg : IsIso (F.map (G.rightDerivedFunctorPlus.map b)) := IsIso.of_isIso_fac_right hr
  let α := derivedExactCohomologyNatIso G q
  have hm := α.hom.naturality b
  change F.map (G.rightDerivedFunctorPlus.map b) ≫ α.hom.app _ =
    α.hom.app _ ≫ G.map ((h B q).map b) at hm
  exact IsIso.of_isIso_fac_left hm.symm

/-- If the kernel and cokernel of the compact coefficient comparison are
supported at finitely many boundary points, the divisor layer lifts without
a splitting of the compact direct image as a complex. -/
theorem compactLeray_lifts_of_finite_boundary [T1Space B] (q : ℤ) {P : D B} {K : D S}
    (e : G.rightDerivedFunctorPlus.obj P ≅ K) (F : RationalSheaves S) (layer : low q K ⟶ J S q F)
    (T : Set B) (hT : T.Finite)
    (hTail : IsZero ((H B (q + 2)).obj (((t B).truncLT q).obj (((t B).truncLT (q + 1)).obj (low q P)))))
    (hIso : ∀ x ∉ T, IsIso ((stalk x).map ((h B q).map (compactLowerToParabolic j G adj q e layer))))
    (x : (H S (q + 1)).obj (J S q F)) (hx : x ∈ (parabolicLayerInclusion j q (q + 1) (J S q F)).hom.range) :
    ∃ (z : (H B (q + 1)).obj P) (w : (H S (q + 1)).obj (low q K)),
      derivedRestriction j G adj (q + 1) e.hom z = (H S (q + 1)).map (((t S).truncLEι q).app K) w ∧
      (H S (q + 1)).map layer w = x := by
  let b := compactLowerToParabolic j G adj q e layer
  let L := (derivedRationalPushforward j).obj (J S q F)
  let : L.IsGE q := rightDerivedFunctorPlus_isGE (rationalSheafPushforward j) (J S q F) q
  let : (low q L).IsGE q := by dsimp [low]; infer_instance
  have hz := kernel_cokernel_cohomology_isZero _ T ((h B q).map b) hT hIso 2 1 (by decide) (by decide)
  have hb := hypercohomology_surjective_of_pure_layer q b hTail hz.1 hz.2
  exact compactLeray_lifts_parabolicLayer j G adj q (q + 1) e layer hb x hx

/-- The compact lift uses only the finite boundary, the canonical coefficient
layer of the open complex, and vanishing below it in the outgoing degree. -/
theorem compactLeray_lifts_of_finite_open_boundary [T1Space B] (q : ℤ) {P : D B} {K : D S}
    (ha : IsIso adj.counit) (e : G.rightDerivedFunctorPlus.obj P ≅ K) (F : RationalSheaves S)
    (layer : low q K ⟶ J S q F) (hLayer : IsIso ((h S q).map layer))
    (T : Set B) (hT : T.Finite) (hOpen : ∀ x ∉ T, ∃ y : S, j y = x)
    (hStalk : ∀ y : S, stalk (j y) ≅ G ⋙ stalk y)
    (hTail : IsZero ((H B (q + 2)).obj (((t B).truncLT q).obj (((t B).truncLT (q + 1)).obj (low q P)))))
    (x : (H S (q + 1)).obj (J S q F)) (hx : x ∈ (parabolicLayerInclusion j q (q + 1) (J S q F)).hom.range) :
    ∃ (z : (H B (q + 1)).obj P) (w : (H S (q + 1)).obj (low q K)),
      derivedRestriction j G adj (q + 1) e.hom z = (H S (q + 1)).map (((t S).truncLEι q).app K) w ∧
      (H S (q + 1)).map layer w = x := by
  let b := (h B q).map (compactLowerToParabolic j G adj q e layer)
  let : IsIso (G.map b) := compactLowerToParabolic_coefficient_open_isIso j G adj q ha e layer hLayer
  apply compactLeray_lifts_of_finite_boundary j G adj q e F layer T hT hTail _ x hx
  intro p hp
  obtain ⟨y, rfl⟩ := hOpen p hp
  let c := hStalk y
  have hn : (stalk (j y)).map b ≫ c.hom.app _ = c.hom.app _ ≫ (stalk y).map (G.map b) :=
    c.hom.naturality b
  exact IsIso.of_isIso_fac_right hn

/-- A parabolic coefficient class has a compact lift whose open first
Leray class is the prescribed one. The map uses the canonical degree-q
cohomology sheaf of the open complex. -/
theorem compactLeray_lifts_coefficient_of_finite_open_boundary [T1Space B]
    (q : ℤ) {P : D B} {K : D S}
    (ha : IsIso adj.counit) (e : G.rightDerivedFunctorPlus.obj P ≅ K)
    (T : Set B) (hT : T.Finite) (hOpen : ∀ x ∉ T, ∃ y : S, j y = x)
    (hStalk : ∀ y : S, stalk (j y) ≅ G ⋙ stalk y)
    (hTail : IsZero ((H B (q + 2)).obj (((t B).truncLT q).obj (((t B).truncLT (q + 1)).obj (low q P)))))
    (x : rationalSheafCohomology S 1 ((h S q).obj K)) (hx : x ∈ parabolicImage j ((h S q).obj K)) :
    ∃ (z : (H B (q + 1)).obj P) (w : (H S (q + 1)).obj (low q K)),
      derivedRestriction j G adj (q + 1) e.hom z = firstStepInclusion K (q + 1) w ∧
      (firstStepToDegreeOne S q).app K w = x := by
  let F := (h S q).obj K
  let p := (placedCohomologyIso S q (q + 1) 1 (by omega)).app F
  let y := p.inv x
  have hy : y ∈ (parabolicLayerInclusion j q (q + 1) (J S q F)).hom.range := by
    rw [← map_parabolicLayerImage_eq j q F] at hx
    obtain ⟨v, hv, he⟩ := hx
    have hnorm := parabolicLayerCohomologyShiftIso_eq_placed j q F
    have hp : p.hom v = x := (congrArg (fun u => u v) hnorm).symm.trans he
    have hv' : p.inv x = v := by
      rw [← hp]
      exact ConcreteCategory.congr_hom p.hom_inv_id v
    change p.inv x ∈ _
    rw [hv']
    exact hv
  obtain ⟨z,w,hzw,hw⟩ := compactLeray_lifts_of_finite_open_boundary j G adj q ha e F
    (lowerToSingle q K) (lowerToSingle_homology_isIso q K) T hT hOpen hStalk hTail y hy
  refine ⟨z, w, hzw, ?_⟩
  have hnorm : (firstStepToDegreeOne S q).app K =
      (H S (q + 1)).map (lowerToSingle q K) ≫ p.hom := by
    simp only [firstStepToDegreeOne, lowerToSingle, Functor.map_comp,
      NatTrans.comp_app, isoWhiskerRight_hom, isoWhiskerLeft_hom,
      whiskerLeft_app, whiskerRight_app, Iso.trans_hom]
    rfl
  rw [hnorm]
  change p.hom ((H S (q + 1)).map (lowerToSingle q K) w) = x
  exact (congrArg (fun v => p.hom v) hw).trans (ConcreteCategory.congr_hom p.inv_hom_id x)

#print axioms compactLowerToParabolic_on_open
#print axioms compactLeray_lifts_of_finite_boundary
#print axioms compactLeray_lifts_of_finite_open_boundary
#print axioms compactLeray_lifts_coefficient_of_finite_open_boundary

end

end MumfordUpstream.CurveCompactBoundaryLift
