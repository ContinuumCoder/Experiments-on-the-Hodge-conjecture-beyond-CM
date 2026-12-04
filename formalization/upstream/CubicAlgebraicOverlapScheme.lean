import MumfordUpstream.CubicAlgebraicOverlapEquations

/-! # Principal equations on the actual common scheme -/

namespace MumfordUpstream.CubicAlgebraicOverlapScheme

open AlgebraicGeometry CategoryTheory HomogeneousIdeal HomogeneousLocalization MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicEquations CubicAlgebraicDivisorCharts
open CubicAlgebraicOverlapEquations CubicProjectiveBaseTransition
open Mumford.CubicDivisorTransition
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem infinityGradedPullback_irrelevant :
    overlapGrading₊ ≤ sourceGrading₊.map infinityGradedPullback :=
  coefficientGraded_irrelevant_le (algebraMap chartBase overlapBase)

private theorem finiteGradedPullback_irrelevant :
    overlapGrading₊ ≤ sourceGrading₊.map finiteGradedPullback :=
  irrelevant_le_map_comp (irrelevant_le_map_comp infinityGradedPullback_irrelevant
    (coefficientGraded_irrelevant_le baseInversion.toRingHom))
    (coordinateScale_irrelevant_le finiteCoordinateScales)

private theorem finite_map_eq :
    overlapToFinite = Proj.map finiteGradedPullback finiteGradedPullback_irrelevant := by
  change Proj.map (coordinateScaleGraded finiteCoordinateScales) (coordinateScale_irrelevant_le finiteCoordinateScales) ≫
    Proj.map (coefficientGraded baseInversion.toRingHom) (coefficientGraded_irrelevant_le baseInversion.toRingHom) ≫
    Proj.map infinityGradedPullback infinityGradedPullback_irrelevant = _
  rw [← Proj.map_comp, ← Proj.map_comp]

private theorem infinity_map_eq :
    overlapToInfinity = Proj.map infinityGradedPullback infinityGradedPullback_irrelevant := rfl

abbrev scaledOpen (i : Fin 5) := Proj.basicOpen overlapGrading (finiteGradedPullback (X i))

theorem scaledOpen_le_inverse (i : Fin 5) :
    scaledOpen i ≤ overlapToFinite ⁻¹ᵁ (cubicCoordinateOpen chartBase i).1 := by
  rw [finite_map_eq]
  rfl

theorem scaledOpen_le_coordinate (i : Fin 5) :
    scaledOpen i ≤ (cubicCoordinateOpen overlapBase i).1 := by
  rw [scaledOpen, finiteGradedPullback_X, Proj.basicOpen_mul]
  exact inf_le_right

theorem infinityOpen_le_inverse (i : Fin 5) :
    (cubicCoordinateOpen overlapBase i).1 ≤ overlapToInfinity ⁻¹ᵁ (cubicCoordinateOpen chartBase i).1 := by
  rw [infinity_map_eq, Proj.map_preimage_basicOpen]
  rw [coefficientGraded_X]

private theorem appLE_of_eq {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g)
    (U : Y.Opens) (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

def finiteSchemeEquationOnOverlap (A : CubicCoefficients ℂ) (i : Fin 5) : Γ(puncturedBaseModel, scaledOpen i) :=
  (overlapToFinite.appLE (cubicCoordinateOpen chartBase i).1 (scaledOpen i) (scaledOpen_le_inverse i)).hom
    (cubicChartEquation (finiteHomogeneousCubic A) i)

def infinitySchemeEquationOnOverlap (A : CubicCoefficients ℂ) (i : Fin 5) : Γ(puncturedBaseModel, scaledOpen i) :=
  (puncturedBaseModel.presheaf.map (homOfLE (scaledOpen_le_coordinate i)).op)
    ((overlapToInfinity.appLE (cubicCoordinateOpen chartBase i).1 (cubicCoordinateOpen overlapBase i).1
      (infinityOpen_le_inverse i)).hom (cubicChartEquation (infinityHomogeneousCubic A) i))

set_option backward.isDefEq.respectTransparency false in
private theorem finiteSchemeEquation_localization (A : CubicCoefficients ℂ) (i : Fin 5) :
    finiteSchemeEquationOnOverlap A i =
      (Proj.awayToSection overlapGrading (finiteGradedPullback (X i))).hom (finiteEquationOnOverlap A i) := by
  unfold finiteSchemeEquationOnOverlap
  rw [appLE_of_eq finite_map_eq (cubicCoordinateOpen chartBase i).1 (scaledOpen i) _ (by rfl)]
  have h := Proj.awayToSection_comp_appLE finiteGradedPullback finiteGradedPullback_irrelevant
    (SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one chartBase i)
  exact congrArg (fun g => g.hom (cubicChartFraction (finiteHomogeneousCubic A) i)) h

set_option backward.isDefEq.respectTransparency false in
private theorem infinityProjectiveFraction (A : CubicCoefficients ℂ) (i : Fin 5)
    (v : MvPolynomial (Fin 5) overlapBase) (hv : infinityGradedPullback (X i) = v)
    (hvHom : v ∈ overlapGrading 1)
    (hV : Proj.basicOpen overlapGrading v ≤
      (Proj.map infinityGradedPullback infinityGradedPullback_irrelevant) ⁻¹ᵁ (cubicCoordinateOpen chartBase i).1) :
    ((Proj.map infinityGradedPullback infinityGradedPullback_irrelevant).appLE
      (cubicCoordinateOpen chartBase i).1 (Proj.basicOpen overlapGrading v) hV).hom
      (cubicChartEquation (infinityHomogeneousCubic A) i) =
      (Proj.awayToSection overlapGrading v).hom
        (Away.mk overlapGrading hvHom 3 (overlapCubicForm A : MvPolynomial (Fin 5) overlapBase)
          (overlapCubicForm A).property) := by
  subst v
  let g := infinityGradedPullback
  let t := (infinityHomogeneousCubic A : MvPolynomial (Fin 5) chartBase)
  let p := cubicChartFraction (infinityHomogeneousCubic A) i
  let u : MvPolynomial (Fin 5) chartBase := X i
  have ha := Proj.awayToSection_comp_appLE g infinityGradedPullback_irrelevant
    (SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one chartBase i)
  have h := congrArg (fun f => f.hom p) ha
  have hh : Away.map g u p = Away.mk overlapGrading hvHom 3 (g t) (overlapCubicForm A).property :=
    Away.map_mk _ _ _ _ _ _
  exact h.trans (congrArg (Proj.awayToSection overlapGrading (g u)).hom hh)

set_option backward.isDefEq.respectTransparency false in
theorem infinityChartEquation_localization (A : CubicCoefficients ℂ) (i : Fin 5) :
    (overlapToInfinity.appLE (cubicCoordinateOpen chartBase i).1 (cubicCoordinateOpen overlapBase i).1
      (infinityOpen_le_inverse i)).hom (cubicChartEquation (infinityHomogeneousCubic A) i) =
      cubicChartEquation (overlapCubicForm A) i := by
  have hgX : infinityGradedPullback (X i) = (X i : MvPolynomial (Fin 5) overlapBase) := coefficientGraded_X _ i
  have hV : (cubicCoordinateOpen overlapBase i).1 ≤
      (Proj.map infinityGradedPullback infinityGradedPullback_irrelevant) ⁻¹ᵁ (cubicCoordinateOpen chartBase i).1 :=
    infinity_map_eq ▸ infinityOpen_le_inverse i
  rw [appLE_of_eq infinity_map_eq (cubicCoordinateOpen chartBase i).1 (cubicCoordinateOpen overlapBase i).1 _ hV]
  exact infinityProjectiveFraction A i (X i) hgX
    (SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one overlapBase i) hV

set_option backward.isDefEq.respectTransparency false in
private theorem infinitySchemeEquation_localization (A : CubicCoefficients ℂ) (i : Fin 5) :
    infinitySchemeEquationOnOverlap A i =
      (Proj.awayToSection overlapGrading (finiteGradedPullback (X i))).hom
        (normalizeFiniteChart i (cubicChartFraction (overlapCubicForm A) i)) := by
  unfold infinitySchemeEquationOnOverlap
  rw [infinityChartEquation_localization]
  have hn := Proj.awayMap_awayToSection overlapGrading (finiteScalingCoefficient_homogeneous i)
    ((finiteGradedPullback_X i).trans (mul_comm _ _))
  exact (congrArg (fun f => f.hom (cubicChartFraction (overlapCubicForm A) i)) hn).symm

/-- The two regular cubic equations define the same principal ideal in the
sections of each actual affine open of the common base model. -/
theorem samePrincipalIdealOnOverlap (A : CubicCoefficients ℂ) (i : Fin 5) :
    Ideal.span {finiteSchemeEquationOnOverlap A i} = Ideal.span {infinitySchemeEquationOnOverlap A i} := by
  let q := (Proj.awayToSection overlapGrading (finiteGradedPullback (X i))).hom
  have hu : IsUnit (q (overlapEquationUnit i)) := (overlapEquationUnit_isUnit i).map q
  have h : infinitySchemeEquationOnOverlap A i =
      q (overlapEquationUnit i) * finiteSchemeEquationOnOverlap A i :=
    (infinitySchemeEquation_localization A i).trans
      ((congrArg q (normalized_overlap_equations A i)).trans
        ((map_mul q _ _).trans (congrArg (q (overlapEquationUnit i) * ·) (finiteSchemeEquation_localization A i).symm)))
  rw [h, Ideal.span_singleton_mul_left_unit hu]

#print axioms samePrincipalIdealOnOverlap

end

end MumfordUpstream.CubicAlgebraicOverlapScheme
