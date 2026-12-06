import MumfordUpstream.CubicProjectiveSimplePoleOverlaps
import MumfordUpstream.CubicProjectiveTopForms

/-! # Global vertical and horizontal volumes over an affine base -/

namespace MumfordUpstream.CubicProjectiveSimplePoleSections

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open CubicProjectiveBaseTransition CubicProjectiveAbsoluteCharts CubicProjectiveSimplePoleLocalFrames
open CubicProjectiveSimplePoleOverlaps CubicRelativeEuler CubicRelativeTwistFrames
open CubicProjectiveExteriorSections CubicProjectiveTopForms
open Mumford.ProjectiveExteriorContraction Mumford.ProjectiveTopVolume Mumford.ProjectiveSimplePoleBasis
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.Quotients.FiniteDescent
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open CoordinateExtensions.MvPolynomial

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] sectionAlgebra
local instance (X : Scheme.{0}) : MonoidalCategory X.Modules := Monoidal.Scheme.Modules.monoidalCategory X

variable {R : Type} [CommRing R] [Algebra ℂ R]

abbrev absoluteForms (R : Type) [CommRing R] [Algebra ℂ R] : (relativeProjectiveFour R).Modules :=
  Exterior.ModuleSheaf.exteriorFormsModuleSheaf (chartModelOverComplex R) 4

abbrev twistedAbsoluteForms (R : Type) [CommRing R] [Algebra ℂ R] (d : ℤ) :=
  absoluteForms R ⊗ relativeTwist R d

def localTwistedVolume (d : ℤ) (i : Fin 5) (a : Forms (absoluteChartRing R i) 4) :
    Γ(twistedAbsoluteForms R d, homogeneousChart R i) :=
  TensorSections.tensorSection (absoluteForms R) (relativeTwist R d) (homogeneousChart R i)
    (nativeExteriorSection (chartModelOverComplex R) 4 (homogeneousChart R i) a) (relativeTwistFrameSection R i d)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
theorem localTwistedVolume_transition (d : ℤ) (i k : Fin 5)
    (p : Forms (absoluteChartRing R i) 4) (q : Forms (absoluteChartRing R k) 4)
    (r : Γ(relativeProjectiveFour R, relativeOverlap R i k))
    (h : formsMap (restrictRight (R := R) i k) 4 q =
      (show overlapRing (R := R) i k from r) • formsMap (restrictLeft (R := R) i k) 4 p) :
    (twistedAbsoluteForms R d).presheaf.map (homOfLE (coordinateOpenOverlap_le_right (R := R) i k)).op
      (localTwistedVolume d k q) =
    (r * (show Γ(relativeProjectiveFour R, relativeOverlap R i k) from (transition (R := R) i k ^ d).val)) •
      (show Γ(twistedAbsoluteForms R d, relativeOverlap R i k) from
        (twistedAbsoluteForms R d).presheaf.map (homOfLE (coordinateOpenOverlap_le_left (R := R) i k)).op
          (localTwistedVolume d i p)) := by
  let X := chartModelOverComplex R
  let M := absoluteForms R
  let T := relativeTwist R d
  let W := relativeOverlap R i k
  let u := transition (R := R) i k
  let hi := coordinateOpenOverlap_le_left (R := R) i k
  let hk := coordinateOpenOverlap_le_right (R := R) i k
  let s : Γ(relativeProjectiveFour R, W) := (u ^ d).val
  let θ := nativeExteriorSection X 4 W
  let p' := nativeExteriorSection X 4 (homogeneousChart R i) p
  let q' := nativeExteriorSection X 4 (homogeneousChart R k) q
  let p₀ := M.presheaf.map (homOfLE hi).op p'
  let a : Γ(T, W) := T.presheaf.map (homOfLE hi).op (relativeTwistFrameSection R i d)
  let b : Γ(T, W) := T.presheaf.map (homOfLE hk).op (relativeTwistFrameSection R k d)
  have hpi : p₀ = θ (formsMap (restrictLeft (R := R) i k) 4 p) := nativeExteriorSection_restrict X 4 hi p
  have hq : M.presheaf.map (homOfLE hk).op q' = r • p₀ :=
    (nativeExteriorSection_restrict X 4 hk q).trans ((congrArg θ h).trans
      ((nativeExteriorSection_smul X 4 W r _).trans (congrArg (r • ·) hpi.symm)))
  have hb : b = s • a := relativeTwistFrameSection_transition R i k d
  let t := TensorSections.tensorSection M T W
  calc
    _ = t (r • p₀) (s • a) := (TensorSections.tensorSection_restrict M T hk q' (relativeTwistFrameSection R k d)).trans
      (congrArg₂ t hq hb)
    _ = (r * s) • t p₀ a := TensorSectionBilinear.tensorSection_smul_both M T W r s p₀ a
    _ = _ := congrArg ((r * s) • ·)
      (TensorSections.tensorSection_restrict M T hi p' (relativeTwistFrameSection R i d)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem localTwistedVolume_compatible (d : ℤ) (i k : Fin 5)
    (p : Forms (absoluteChartRing R i) 4) (q : Forms (absoluteChartRing R k) 4)
    (h : formsMap (restrictRight (R := R) i k) 4 q =
      (↑(transition (R := R) i k ^ (-d)) : overlapRing (R := R) i k) •
        formsMap (restrictLeft (R := R) i k) 4 p) :
    (twistedAbsoluteForms R d).presheaf.map (homOfLE (coordinateOpenOverlap_le_left (R := R) i k)).op
      (localTwistedVolume d i p) =
    (twistedAbsoluteForms R d).presheaf.map (homOfLE (coordinateOpenOverlap_le_right (R := R) i k)).op
      (localTwistedVolume d k q) := by
  let u := transition (R := R) i k
  let W := relativeOverlap R i k
  let a : Γ(relativeProjectiveFour R, W) := (u ^ (-d)).val
  let b : Γ(relativeProjectiveFour R, W) := (u ^ d).val
  have hrs : a * b = 1 :=
    congrArg Units.val ((zpow_add u (-d) d).symm.trans (by rw [neg_add_cancel, zpow_zero]))
  have hc := localTwistedVolume_transition d i k p q a h
  rw [hrs, one_smul] at hc
  exact hc.symm

def verticalRawVolume (i : Fin 5) : Forms (absoluteChartRing R i) 4 :=
  coordinateTopForm ℂ (fiberCoordinate R i) i

def horizontalRawVolume (F : AbsoluteCoordinateFrames R) (i j : Fin 5) : Forms (absoluteChartRing R i) 4 :=
  wedgeBase (KaehlerDifferential.D ℂ (absoluteChartRing R i) (baseValue R (homogeneousChart R i) F.baseParameter))
    (coordinateContraction ℂ (fiberCoordinate R i) (Pi.single j 1) i)

private theorem map_horizontalRawVolume {A B : CommAlgCat.{0} ℂ} (f : A ⟶ B) (x v : Fin 5 → A)
    (δ : Ω[A⁄ℂ]) (i : Fin 5) :
    formsMap f 4 (wedgeBase δ (coordinateContraction ℂ x v i)) =
      wedgeBase (oneFormsMap f δ) (coordinateContraction ℂ (f ∘ x) (f ∘ v) i) := by
  rw [coordinateContraction, map_sum, map_sum, coordinateContraction, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_smul, formsMap_smul, wedgeBase_apply, formsMap_mk, map_mul, map_pow,
    map_neg, map_one, map_sub, Function.comp_apply]
  apply congrArg (_ • ·)
  apply congrArg (exteriorPower.ιMulti B 4)
  funext k
  refine Fin.cases ?_ (fun m => ?_) k
  · simp only [Fin.cons_zero]
  · simp only [Fin.cons_succ, oneFormsMap_D]

private theorem map_ambientColumn {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (j : Fin 5) :
    f ∘ (Pi.single j 1 : Fin 5 → A) = (Pi.single j 1 : Fin 5 → B) := by
  funext k
  by_cases h : k = j
  · subst k
    simp
  · simp [Pi.single_eq_of_ne h]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
theorem verticalSection_compatible (F : AbsoluteCoordinateFrames R) (i k : Fin 5) :
    (twistedAbsoluteForms R 5).presheaf.map (homOfLE (coordinateOpenOverlap_le_left (R := R) i k)).op
      (localTwistedVolume 5 i (verticalRawVolume (R := R) i)) =
    (twistedAbsoluteForms R 5).presheaf.map (homOfLE (coordinateOpenOverlap_le_right (R := R) i k)).op
      (localTwistedVolume 5 k (verticalRawVolume (R := R) k)) := by
  apply localTwistedVolume_compatible
  let A := overlapRing (R := R) i k
  let u := transition (R := R) i k
  let z : A := (u ^ (-(5 : ℤ))).val
  let a := coordinateTopForm ℂ (coordLeft (R := R) i k) i
  let b := coordinateTopForm ℂ (coordRight (R := R) i k) k
  have hl : formsMap (restrictLeft (R := R) i k) 4 (verticalRawVolume (R := R) i) = a :=
    formsMap_coordinateTopForm (restrictLeft (R := R) i k) (fiberCoordinate R i) i
  have hr : formsMap (restrictRight (R := R) i k) 4 (verticalRawVolume (R := R) k) = b :=
    formsMap_coordinateTopForm (restrictRight (R := R) i k) (fiberCoordinate R k) k
  have hu : z = (↑u⁻¹ : A) ^ 5 := by
    change (↑(u ^ (-(5 : ℤ))) : A) = _
    rw [zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val]
  exact hr.trans ((verticalVolume_transition F i k).trans
    ((congrArg (fun t : A => t • a) hu.symm).trans (congrArg (z • ·) hl.symm)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
theorem horizontalSection_compatible (F : AbsoluteCoordinateFrames R) (i k j : Fin 5) :
    (twistedAbsoluteForms R 4).presheaf.map (homOfLE (coordinateOpenOverlap_le_left (R := R) i k)).op
      (localTwistedVolume 4 i (horizontalRawVolume F i j)) =
    (twistedAbsoluteForms R 4).presheaf.map (homOfLE (coordinateOpenOverlap_le_right (R := R) i k)).op
      (localTwistedVolume 4 k (horizontalRawVolume F k j)) := by
  apply localTwistedVolume_compatible
  let W := relativeOverlap R i k
  let A := overlapRing (R := R) i k
  let u := transition (R := R) i k
  let dx := KaehlerDifferential.D ℂ A (baseValue R W F.baseParameter)
  let v : Fin 5 → A := Pi.single j 1
  let l := restrictLeft (R := R) i k
  let r := restrictRight (R := R) i k
  have hl : oneFormsMap l (KaehlerDifferential.D ℂ (absoluteChartRing R i)
      (baseValue R (homogeneousChart R i) F.baseParameter)) = dx :=
    (oneFormsMap_D l _).trans (congrArg (KaehlerDifferential.D ℂ A)
      (baseValue_restrict R F.baseParameter (coordinateOpenOverlap_le_left (R := R) i k)))
  have hr : oneFormsMap r (KaehlerDifferential.D ℂ (absoluteChartRing R k)
      (baseValue R (homogeneousChart R k) F.baseParameter)) = dx :=
    (oneFormsMap_D r _).trans (congrArg (KaehlerDifferential.D ℂ A)
      (baseValue_restrict R F.baseParameter (coordinateOpenOverlap_le_right (R := R) i k)))
  have hv : (u : A) • ((↑u⁻¹ : A) • v) + (0 : A) • coordRight (R := R) i k = v := by
    rw [smul_smul, Units.mul_inv, one_smul, zero_smul, add_zero]
  have hc := coordinateContraction_transition_of_frames F i k ((↑u⁻¹ : A) • v) 0
  rw [hv, coordinateContraction_smul, smul_smul] at hc
  have hU : (↑(u ^ (-(4 : ℤ))) : A) = (↑u⁻¹ : A) ^ 3 * (↑u⁻¹ : A) := by
    rw [zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val, ← pow_succ]
  let a := coordinateContraction ℂ (coordLeft (R := R) i k) v i
  let b := coordinateContraction ℂ (coordRight (R := R) i k) v k
  let δi := KaehlerDifferential.D ℂ (absoluteChartRing R i) (baseValue R (homogeneousChart R i) F.baseParameter)
  let δk := KaehlerDifferential.D ℂ (absoluteChartRing R k) (baseValue R (homogeneousChart R k) F.baseParameter)
  let z : A := (u ^ (-(4 : ℤ))).val
  have hLeft : formsMap l 4 (horizontalRawVolume F i j) = wedgeBase dx a :=
    (map_horizontalRawVolume l (fiberCoordinate R i) (Pi.single j 1) δi i).trans
      (congrArg₂ (fun c d => wedgeBase c d) hl
        (congrArg (fun w => coordinateContraction ℂ (coordLeft (R := R) i k) w i) (map_ambientColumn l.hom.toRingHom j)))
  have hRight : formsMap r 4 (horizontalRawVolume F k j) = wedgeBase dx b :=
    (map_horizontalRawVolume r (fiberCoordinate R k) (Pi.single j 1) δk k).trans
      (congrArg₂ (fun c d => wedgeBase c d) hr
        (congrArg (fun w => coordinateContraction ℂ (coordRight (R := R) i k) w k) (map_ambientColumn r.hom.toRingHom j)))
  have hb : b = z • a := hc.trans (congrArg (fun t : A => t • a) hU.symm)
  exact hRight.trans ((congrArg (wedgeBase dx) hb).trans
    (((wedgeBase dx).map_smul z a).trans (congrArg (z • ·) hLeft.symm)))

private theorem globalVertical_exists (F : AbsoluteCoordinateFrames R) :
    ∃ g : Line.Bundles.structureModule (relativeProjectiveFour R) ⟶ twistedAbsoluteForms R 5,
      ∀ i, g.app (homogeneousChart R i) (1 : Γ(relativeProjectiveFour R, homogeneousChart R i)) =
        localTwistedVolume 5 i (verticalRawVolume (R := R) i) :=
  (SectionOverlap.Construction.SectionOverlapGluing.glue (X := relativeProjectiveFour R)
    (twistedAbsoluteForms R 5) (homogeneousChart R) (relativeChartCover R).exists_mem
    (relativeOverlap R) (coordinateOpenOverlap_le_left (R := R)) (coordinateOpenOverlap_le_right (R := R))
    (coordinateOpenOverlap_eq (R := R)) (fun i => localTwistedVolume 5 i (verticalRawVolume (R := R) i))
    (verticalSection_compatible F)).exists

private theorem globalHorizontal_exists (F : AbsoluteCoordinateFrames R) (j : Fin 5) :
    ∃ g : Line.Bundles.structureModule (relativeProjectiveFour R) ⟶ twistedAbsoluteForms R 4,
      ∀ i, g.app (homogeneousChart R i) (1 : Γ(relativeProjectiveFour R, homogeneousChart R i)) =
        localTwistedVolume 4 i (horizontalRawVolume F i j) :=
  (SectionOverlap.Construction.SectionOverlapGluing.glue (X := relativeProjectiveFour R)
    (twistedAbsoluteForms R 4) (homogeneousChart R) (relativeChartCover R).exists_mem
    (relativeOverlap R) (coordinateOpenOverlap_le_left (R := R)) (coordinateOpenOverlap_le_right (R := R))
    (coordinateOpenOverlap_eq (R := R)) (fun i => localTwistedVolume 4 i (horizontalRawVolume F i j))
    (fun i k => horizontalSection_compatible F i k j)).exists

def globalVerticalVolume (F : AbsoluteCoordinateFrames R) := (globalVertical_exists F).choose
def globalHorizontalVolume (F : AbsoluteCoordinateFrames R) (j : Fin 5) := (globalHorizontal_exists F j).choose

theorem globalVerticalVolume_app (F : AbsoluteCoordinateFrames R) (i : Fin 5) :
    (globalVerticalVolume F).app (homogeneousChart R i) (1 : Γ(relativeProjectiveFour R, homogeneousChart R i)) =
      localTwistedVolume 5 i (verticalRawVolume (R := R) i) :=
  (globalVertical_exists F).choose_spec i

theorem globalHorizontalVolume_app (F : AbsoluteCoordinateFrames R) (i j : Fin 5) :
    (globalHorizontalVolume F j).app (homogeneousChart R i) (1 : Γ(relativeProjectiveFour R, homogeneousChart R i)) =
      localTwistedVolume 4 i (horizontalRawVolume F i j) :=
  (globalHorizontal_exists F j).choose_spec i

#print axioms globalVerticalVolume_app
#print axioms globalHorizontalVolume_app

end

end MumfordUpstream.CubicProjectiveSimplePoleSections
