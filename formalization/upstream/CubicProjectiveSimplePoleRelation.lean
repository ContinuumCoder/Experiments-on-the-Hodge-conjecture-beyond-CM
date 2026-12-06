import MumfordUpstream.CubicProjectiveSimplePoleSections
import MumfordUpstream.CubicProjectiveTensorSectionLinear
import MumfordUpstream.CubicProjectiveFreeSections
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.ProjectiveCoordinatesApp

/-! # The actual section relation among the five horizontal volumes -/

namespace MumfordUpstream.CubicProjectiveSimplePoleRelation

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open CubicProjectiveAbsoluteCharts CubicProjectiveSimplePoleLocalFrames CubicProjectiveSimplePoleSections
open CubicProjectiveExteriorSections CubicProjectiveTensorSectionLinear CubicProjectiveFreeSections
open CubicRelativeEuler CubicRelativeTwistFrames
open Mumford.ProjectiveExteriorContraction Mumford.ProjectiveSimplePoleBasis
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.Quotients.FiniteDescent
open OAI.AlgebraicGeometry.Quotients.FiniteDescent.ProjectiveCoordinatesApp.Construction
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open CoordinateExtensions.MvPolynomial

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
local instance (X : Scheme.{0}) : MonoidalCategory X.Modules := Monoidal.Scheme.Modules.monoidalCategory X

variable {R : Type} [CommRing R] [Algebra ℂ R]

abbrev positiveBundle (R : Type) [CommRing R] : Line.Bundles.LineBundle (relativeProjectiveFour R) :=
  ProjectiveCoordinates.bundle (R := R) (0 : Fin 5)

abbrev coordinateSection (R : Type) [CommRing R] (j : Fin 5) :=
  ProjectiveCoordinates.sectionHom (R := R) (0 : Fin 5) j

private abbrev structureModule (R : Type) [CommRing R] := Line.Bundles.structureModule (relativeProjectiveFour R)

set_option backward.isDefEq.respectTransparency false in
theorem coordinateSection_local_scale (i j : Fin 5) :
    (coordinateSection R j).val.app (op (homogeneousChart R i)) (1 : Γ(relativeProjectiveFour R, homogeneousChart R i)) =
      (show Γ(relativeProjectiveFour R, homogeneousChart R i) from fiberCoordinate R i j) •
        (show Γ((positiveBundle R).sheaf, homogeneousChart R i) from
          (coordinateSection R i).val.app (op (homogeneousChart R i)) (1 : Γ(relativeProjectiveFour R, homogeneousChart R i))) := by
  let U := homogeneousChart R i
  let r : Γ(relativeProjectiveFour R, U) := fiberCoordinate R i j
  let P := (positiveBundle R).sheaf
  let E := ProjectiveCoordinates.frame (R := R) i (0 : Fin 5)
  let p := FrameSections.overTrivializationSection P U E
  have hj : (coordinateSection R j).val.app (op U) (1 : Γ(relativeProjectiveFour R, U)) = p r :=
    ProjectiveCoordinates.sectionHom_app (R := R) i 0 j
  have hi : (coordinateSection R i).val.app (op U) (1 : Γ(relativeProjectiveFour R, U)) = p 1 :=
    (ProjectiveCoordinates.sectionHom_app (R := R) i 0 i).trans
      (congrArg p (coordinateHyperplaneLocalEquation_self (R := R) i))
  have hp : r • p 1 = p r := (FrameSections.overTrivializationSection_smul P U E r 1).trans (congrArg p (mul_one r))
  exact hj.trans (hp.symm.trans (congrArg (fun z : Γ(P, U) => r • z) hi.symm))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
private theorem horizontal_sections_relation (F : AbsoluteCoordinateFrames R) (i : Fin 5) :
    (∑ j : Fin 5, (show Γ(relativeProjectiveFour R, homogeneousChart R i) from fiberCoordinate R i j) •
      localTwistedVolume 4 i (horizontalRawVolume F i j)) = 0 := by
  let X := chartModelOverComplex R
  let U := homogeneousChart R i
  let A := absoluteChartRing R i
  let x := fiberCoordinate R i
  let δ := KaehlerDifferential.D ℂ A (baseValue R U F.baseParameter)
  let V := nativeExteriorSectionLinearMap X 4 U
  let T := tensorSectionLinearLeft (absoluteForms R) (relativeTwist R 4) U (relativeTwistFrameSection R i 4)
  let W := wedgeBase (A := A) δ
  let L : (⋀[A]^3 Ω[A⁄ℂ]) →ₗ[Γ(relativeProjectiveFour R, U)] Γ(twistedAbsoluteForms R 4, U) := T.comp (V.comp W)
  let c (j : Fin 5) := coordinateContraction ℂ x (Pi.single j 1) i
  have hi : x i = 1 := coordinateHyperplaneLocalEquation_self (R := R) i
  have h : (∑ j : Fin 5, x j • c j) = 0 :=
    (coordinateContraction_eq_columns ℂ x x i).symm.trans (coordinateContraction_radial ℂ x i hi)
  change (∑ j : Fin 5, (show Γ(relativeProjectiveFour R, U) from x j) • L (c j)) = 0
  calc
    _ = ∑ j : Fin 5, L ((show Γ(relativeProjectiveFour R, U) from x j) • c j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact (L.map_smul _ _).symm
    _ = L (∑ j : Fin 5, (show Γ(relativeProjectiveFour R, U) from x j) • c j) := (map_sum L _ _).symm
    _ = 0 := (congrArg L h).trans (map_zero L)

def horizontalRelation (F : AbsoluteCoordinateFrames R) :
    structureModule R ⊗ structureModule R ⟶ (positiveBundle R).sheaf ⊗ twistedAbsoluteForms R 4 :=
  ∑ j : Fin 5, coordinateSection R j ⊗ₘ globalHorizontalVolume F j

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
private theorem horizontalRelation_local (F : AbsoluteCoordinateFrames R) (i : Fin 5) :
    (horizontalRelation F).val.app (op (homogeneousChart R i))
      (TensorSections.tensorSection (structureModule R) (structureModule R) (homogeneousChart R i)
        (1 : Γ(relativeProjectiveFour R, homogeneousChart R i)) (1 : Γ(relativeProjectiveFour R, homogeneousChart R i))) = 0 := by
  let X := relativeProjectiveFour R
  let U := homogeneousChart R i
  let O := structureModule R
  let p := TensorSections.tensorSection O O U (1 : Γ(X, U)) (1 : Γ(X, U))
  let G := sectionEvaluation X U
  let P := (positiveBundle R).sheaf
  let T := twistedAbsoluteForms R 4
  let ξ : Γ(P, U) := (coordinateSection R i).val.app (op U) (1 : Γ(X, U))
  let L := tensorSectionLinearRight P T U ξ
  let g (j : Fin 5) := coordinateSection R j ⊗ₘ globalHorizontalVolume F j
  let c (j : Fin 5) := localTwistedVolume 4 i (horizontalRawVolume F i j)
  have hEval (j : Fin 5) : G.map (g j) p = L ((show Γ(X, U) from fiberCoordinate R i j) • c j) := by
    let a : Γ(X, U) := fiberCoordinate R i j
    have hMap := TensorFrameSections.tensorSection_map (X := X)
      (coordinateSection R j) (globalHorizontalVolume F j) U (1 : Γ(X, U)) (1 : Γ(X, U))
    have hScale := congrArg₂ (TensorSections.tensorSection P T U)
      (coordinateSection_local_scale (R := R) i j) (globalHorizontalVolume_app F i j)
    have hMove : TensorSections.tensorSection P T U (a • ξ) (c j) = L (a • c j) :=
      (TensorSectionBilinear.tensorSection_smul_left P T U a ξ (c j)).trans
        (TensorSectionBilinear.tensorSection_smul_right P T U a ξ (c j)).symm
    exact hMap.trans (hScale.trans hMove)
  change G.map (∑ j : Fin 5, g j) p = 0
  rw [G.map_sum]
  change (∑ j : Fin 5, G.map (g j)).hom p = 0
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  calc
    _ = ∑ j : Fin 5, L ((show Γ(X, U) from fiberCoordinate R i j) • c j) := Finset.sum_congr rfl (fun j _ => hEval j)
    _ = L (∑ j : Fin 5, (show Γ(X, U) from fiberCoordinate R i j) • c j) := (map_sum L _ _).symm
    _ = _ := (congrArg L (horizontal_sections_relation F i)).trans (map_zero L)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
theorem horizontalRelation_zero (F : AbsoluteCoordinateFrames R) : horizontalRelation F = 0 := by
  let X := relativeProjectiveFour R
  let O := structureModule R
  let T := (positiveBundle R).sheaf ⊗ twistedAbsoluteForms R 4
  let E := TensorSections.unitObjTensorIso X
  let t : O ⟶ T := E.inv ≫ horizontalRelation F
  have ht (i : Fin 5) : t.app (homogeneousChart R i) (1 : Γ(X, homogeneousChart R i)) = 0 := by
    let U := homogeneousChart R i
    let p := TensorSections.tensorSection O O U (1 : Γ(X, U)) (1 : Γ(X, U))
    have hE : E.hom.val.app (op U) p = (1 : Γ(X, U)) :=
      (TensorFrameSections.unitObjTensorIso_hom_tensorSection X U 1 1).trans (mul_one (1 : Γ(X, U)))
    have hInv : E.inv.val.app (op U) (1 : Γ(X, U)) = p :=
      (congrArg (fun x => E.inv.val.app (op U) x) hE.symm).trans
        (SectionIdentities.Scheme.Modules.iso_inv_hom_app_applyT E.symm (op U) p)
    change (horizontalRelation F).val.app (op U) (E.inv.val.app (op U) (1 : Γ(X, U))) = _
    exact (congrArg (fun x => (horizontalRelation F).val.app (op U) x) hInv).trans (horizontalRelation_local F i)
  obtain ⟨z, _, hz⟩ := SectionOverlap.Construction.SectionOverlapGluing.glue (X := X)
    T (homogeneousChart R) (relativeChartCover R).exists_mem (relativeOverlap R)
    (coordinateOpenOverlap_le_left (R := R)) (coordinateOpenOverlap_le_right (R := R))
    (coordinateOpenOverlap_eq (R := R)) (fun _ => 0) (fun i k => (map_zero _).trans (map_zero _).symm)
  have hzero (i : Fin 5) : (0 : O ⟶ T).app (homogeneousChart R i) (1 : Γ(X, homogeneousChart R i)) = 0 := rfl
  have h := (hz t ht).trans (hz 0 hzero).symm
  have hcomp : E.inv ≫ (0 : O ⊗ O ⟶ T) = 0 := comp_zero
  exact (cancel_epi E.inv).mp (h.trans hcomp.symm)

#print axioms horizontal_sections_relation
#print axioms horizontalRelation_zero

end

end MumfordUpstream.CubicProjectiveSimplePoleRelation
