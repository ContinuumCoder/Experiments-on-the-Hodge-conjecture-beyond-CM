import MumfordUpstream.CubicProjectiveSimplePoleLocalFrames
import MumfordUpstream.CubicRelativeTwistFrames
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Localization.Module

/-! # The absolute volume frames across the projective coordinate overlaps -/

namespace MumfordUpstream.CubicProjectiveSimplePoleOverlaps

open AlgebraicGeometry CategoryTheory Opposite
open CubicProjectiveBaseTransition CubicProjectiveAbsoluteCharts CubicProjectiveSimplePoleLocalFrames
open CubicRelativeEuler CubicRelativeTwistFrames
open Mumford.ProjectiveVolumeContraction Mumford.ProjectiveTopVolume Mumford.ProjectiveExteriorContraction
open Mumford.ProjectiveSimplePoleBasis
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open CoordinateExtensions.MvPolynomial

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] sectionAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R]

abbrev overlapRing (i k : Fin 5) := (sectionAlgebras ℂ (chartModelOverComplex R)).obj (op (relativeOverlap R i k))

abbrev restrictLeft (i k : Fin 5) := (sectionAlgebras ℂ (chartModelOverComplex R)).map
  (homOfLE (coordinateOpenOverlap_le_left (R := R) i k)).op

abbrev restrictRight (i k : Fin 5) := (sectionAlgebras ℂ (chartModelOverComplex R)).map
  (homOfLE (coordinateOpenOverlap_le_right (R := R) i k)).op

abbrev coordLeft (i k j : Fin 5) : overlapRing (R := R) i k := restrictLeft (R := R) i k (fiberCoordinate R i j)
abbrev coordRight (i k j : Fin 5) : overlapRing (R := R) i k := restrictRight (R := R) i k (fiberCoordinate R k j)
abbrev transition (i k : Fin 5) : (overlapRing (R := R) i k)ˣ := coordinateOpenTransitionUnit (R := R) i k

set_option backward.isDefEq.respectTransparency false in
private theorem overlapBasis_exists (F : AbsoluteCoordinateFrames R) (i k : Fin 5) :
    Nonempty (Module.Basis (Fin 5) (overlapRing (R := R) i k) Ω[overlapRing (R := R) i k⁄ℂ]) := by
  let X := chartModelOverComplex R
  let U := homogeneousChart R i
  let A := absoluteChartRing R i
  let r : A := fiberCoordinate R i k
  let W := X.left.basicOpen r
  let B := (sectionAlgebras ℂ X).obj (op W)
  let g := ((sectionAlgebras ℂ X).map (homOfLE (X.left.basicOpen_le r)).op).hom
  let : Algebra A B := g.toRingHom.toAlgebra
  let : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq' (RingHom.ext (fun c => (g.commutes c).symm))
  let hU := MvPolynomialClosure.MvPolynomial.coordinateOpen_isAffineOpen (R := R) i
  let : IsLocalization.Away r B := hU.isLocalization_of_eq_basicOpen r (homOfLE (X.left.basicOpen_le r)) rfl
  let d := KaehlerDifferential.map ℂ ℂ A B
  let : IsLocalizedModule (Submonoid.powers r) d := KaehlerDifferential.isLocalizedModule_map ℂ A B (Submonoid.powers r)
  let b := (F.basis i).ofIsLocalizedModule B (Submonoid.powers r) d
  have hw : W = relativeOverlap R i k := coordinateHyperplaneLocalEquation_basicOpen (R := R) i k
  exact (congrArg (fun T => Nonempty (Module.Basis (Fin 5)
    ((sectionAlgebras ℂ X).obj (op T)) Ω[(sectionAlgebras ℂ X).obj (op T)⁄ℂ])) hw).mp ⟨b⟩

private theorem coordLeft_eq_mul (i k j : Fin 5) :
    coordLeft (R := R) i k j = (transition (R := R) i k : overlapRing (R := R) i k) * coordRight (R := R) i k j :=
  coordinateHyperplaneLocalEquation_restrict_eq_transition_mul (R := R) i k j

private theorem coordRight_eq_inv_mul (i k j : Fin 5) :
    coordRight (R := R) i k j = (↑((transition (R := R) i k)⁻¹) : overlapRing (R := R) i k) * coordLeft (R := R) i k j := by
  rw [coordLeft_eq_mul, ← mul_assoc, Units.inv_mul, one_mul]

private theorem coordLeft_at_pivot (i k : Fin 5) : coordLeft (R := R) i k i = 1 := by
  have h : fiberCoordinate R i i = (1 : absoluteChartRing R i) := coordinateHyperplaneLocalEquation_self (R := R) i
  let f := (restrictLeft (R := R) i k).hom
  exact (congrArg f h).trans (map_one f)

private theorem coordRight_at_pivot (i k : Fin 5) : coordRight (R := R) i k k = 1 := by
  have h : fiberCoordinate R k k = (1 : absoluteChartRing R k) := coordinateHyperplaneLocalEquation_self (R := R) k
  let f := (restrictRight (R := R) i k).hom
  exact (congrArg f h).trans (map_one f)

private theorem chartDerivation_transition (i k : Fin 5) (D : Derivation ℂ (overlapRing (R := R) i k) (overlapRing (R := R) i k)) :
    (fun j => D (coordRight (R := R) i k j)) =
      chartLift (coordLeft (R := R) i k) (fun j => D (coordLeft (R := R) i k j)) k (transition (R := R) i k) := by
  funext j
  let A := overlapRing (R := R) i k
  let u := transition (R := R) i k
  let y := coordRight (R := R) i k j
  have h₀ : D (coordLeft (R := R) i k j) = (u : A) • D y + y • D (u : A) := by
    rw [← D.leibniz]
    exact congrArg D (coordLeft_eq_mul (R := R) i k j)
  have h₁ : D y = (↑u⁻¹ : A) • D (coordLeft (R := R) i k j) -
      ((↑u⁻¹ : A) * y) • D (coordLeft (R := R) i k k) := by
    rw [← show (u : A) = coordLeft (R := R) i k k from rfl, h₀, smul_add, smul_smul, smul_smul,
      Units.inv_mul, one_smul, add_sub_cancel_right]
  have hy : y = (↑u⁻¹ : A) * coordLeft (R := R) i k j := coordRight_eq_inv_mul (R := R) i k j
  rw [h₁, chartLift_apply, hy]
  simp only [smul_eq_mul]
  ring

/-- The signed vertical volume changes by the fifth inverse power on
the actual standard overlap, with the base held fixed. -/
theorem verticalVolume_transition (F : AbsoluteCoordinateFrames R) (i k : Fin 5) :
    coordinateTopForm ℂ (coordRight (R := R) i k) k =
      (↑((transition (R := R) i k)⁻¹) : overlapRing (R := R) i k) ^ 5 • coordinateTopForm ℂ (coordLeft (R := R) i k) i := by
  obtain ⟨b⟩ := overlapBasis_exists F i k
  have hy : coordRight (R := R) i k = (↑((transition (R := R) i k)⁻¹) : overlapRing (R := R) i k) • coordLeft (R := R) i k := by
    funext j
    exact coordRight_eq_inv_mul (R := R) i k j
  exact coordinateTopForm_transition ℂ b _ _ i k (transition (R := R) i k)
    (coordLeft_at_pivot (R := R) i k) (coordRight_at_pivot (R := R) i k) hy (chartDerivation_transition (R := R) i k)

theorem coordinateContraction_transition_of_frames (F : AbsoluteCoordinateFrames R) (i k : Fin 5)
    (v : Fin 5 → overlapRing (R := R) i k) (a : overlapRing (R := R) i k) :
    coordinateContraction ℂ (coordRight (R := R) i k)
      ((transition (R := R) i k : overlapRing (R := R) i k) • v + a • coordRight (R := R) i k) k =
    (↑((transition (R := R) i k)⁻¹) : overlapRing (R := R) i k) ^ 3 •
      coordinateContraction ℂ (coordLeft (R := R) i k) v i := by
  obtain ⟨b⟩ := overlapBasis_exists F i k
  have hy : coordRight (R := R) i k = (↑((transition (R := R) i k)⁻¹) : overlapRing (R := R) i k) • coordLeft (R := R) i k := by
    funext j
    exact coordRight_eq_inv_mul (R := R) i k j
  exact coordinateContraction_transition ℂ b _ _ v i k (transition (R := R) i k)
    (coordLeft_at_pivot (R := R) i k) rfl hy a

#print axioms verticalVolume_transition
#print axioms coordinateContraction_transition_of_frames

end

end MumfordUpstream.CubicProjectiveSimplePoleOverlaps
