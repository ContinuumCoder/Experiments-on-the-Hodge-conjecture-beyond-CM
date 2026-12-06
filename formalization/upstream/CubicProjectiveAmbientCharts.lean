import MumfordUpstream.CubicProjectiveForms
import OAI.AlgebraicGeometry.SheafCohomology.Projective.ToSpecZero

/-! # Complex algebras of the literal projective chart opens -/

namespace MumfordUpstream.CubicProjectiveAmbientCharts

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial Opposite
open CubicProjectiveKoszul CubicProjectiveEulerCharts CubicProjectiveForms
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev ambientChartAlgebra (i : Fin 5) :=
  (sectionAlgebras ℂ projectiveFourOver).obj (op (chart i))

private abbrev grading := ProjectiveSpace.projectiveGrading 4

private abbrev awayChartIso (i : Fin 5) :=
  Proj.basicOpenIsoAway grading (X i)
    (SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one ℂ i) one_pos

private theorem ambientChartConstants (i : Fin 5) (c : ℂ) :
    chartPolynomialEquiv i (algebraMap ℂ (ambientChartAlgebra i) c) = (C c : ChartPolynomial i) := by
  have hs := ToSpecZero.Proj_structure_section_square grading (ProjectiveSpace.degreeZeroConstants 4).toRingHom
    (X i) (SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one ℂ i) one_pos
  have h := ConcreteCategory.congr_hom hs c
  change (awayChartIso i).inv (algebraMap ℂ (ambientChartAlgebra i) c) =
      (fromZeroRingHom grading (Submonoid.powers (X i))) (ProjectiveSpace.degreeZeroConstants 4 c) at h
  have hc : (fromZeroRingHom grading (Submonoid.powers (X i))) (ProjectiveSpace.degreeZeroConstants 4 c) =
      SpaceChart.MvPolynomial.awayConst ℂ i c := by
    apply HomogeneousLocalization.val_injective
    rw [SpaceChart.MvPolynomial.val_awayConst]
    rfl
  change SpaceChart.MvPolynomial.chartRingEquiv ℂ i ((awayChartIso i).inv (algebraMap ℂ (ambientChartAlgebra i) c)) = _
  rw [h, hc]
  change SpaceChart.MvPolynomial.dehomogenizeAt ℂ i (SpaceChart.MvPolynomial.awayConst ℂ i c) = _
  rw [SpaceChart.MvPolynomial.awayConst, SpaceChart.MvPolynomial.dehomogenizeAt_mk,
    SpaceChart.MvPolynomial.dehomogenizeAux_C]

/-- The polynomial chart isomorphism, retaining its complex algebra structure. -/
def ambientChartAlgEquiv (i : Fin 5) : ambientChartAlgebra i ≃ₐ[ℂ] ChartPolynomial i where
  toRingEquiv := chartPolynomialEquiv i
  commutes' := ambientChartConstants i

/-- The intrinsic coordinate (X_j/X_i) in the literal standard-chart algebra. -/
def ambientCoordinate (i j : Fin 5) : ambientChartAlgebra i :=
  CoordinateExtensions.MvPolynomial.coordinateHyperplaneLocalEquation (R := ℂ) i j

theorem ambientChartAlgEquiv_coordinate (i j : Fin 5) :
    ambientChartAlgEquiv i (ambientCoordinate i j) = normalizedCoordinate i j :=
  chartPolynomialEquiv_equation i j

/-- The basis of the Kähler module on the standard chart, indexed by the
coordinates other than (X_i). -/
def ambientChartKaehlerBasis (i : Fin 5) :
    Module.Basis (ChartIndex i) (ambientChartAlgebra i) Ω[ambientChartAlgebra i⁄ℂ] :=
  transportedPolynomialKaehlerBasis (ambientChartAlgEquiv i)

theorem ambientChartKaehlerBasis_apply (i : Fin 5) (j : ChartIndex i) :
    ambientChartKaehlerBasis i j = KaehlerDifferential.D ℂ (ambientChartAlgebra i) (ambientCoordinate i j) := by
  have h := transportedPolynomialKaehlerBasis_apply (ambientChartAlgEquiv i) j
  have hj : (ambientChartAlgEquiv i).symm (X j) = ambientCoordinate i j := by
    apply (ambientChartAlgEquiv i).injective
    rw [AlgEquiv.apply_symm_apply, ambientChartAlgEquiv_coordinate, normalizedCoordinate_ne]
  exact h.trans (congrArg (KaehlerDifferential.D ℂ (ambientChartAlgebra i)) hj)

#print axioms ambientChartConstants
#print axioms ambientChartAlgEquiv_coordinate
#print axioms ambientChartKaehlerBasis_apply

end

end MumfordUpstream.CubicProjectiveAmbientCharts
