import MumfordUpstream.CubicCompactPivotJacobian
import MumfordUpstream.CubicAlgebraicProper

/-! The projective point with only its last homogeneous coordinate nonzero
lies on the cubic over every value of either affine base parameter. -/

namespace MumfordUpstream.CubicCompactPivotChart

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open CubicAlgebraicAmbient CubicAlgebraicEquations CubicAlgebraicDivisorCharts
open CubicAlgebraicDivisorOverlap CubicProjectiveBaseTransition
open CubicAmbientTopology CubicRelativePurity Mumford.CubicDivisorTransition
open Mumford.Cubic (ProjectivePatchIndex dehomogenizedLift)
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open SpaceChart.MvPolynomial

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private abbrev p : Fin 5 := 4
private abbrev V (k : ℂ) : ProjectivePatchIndex p → ℂ := fun j => if j.val = 0 then k else 0
private abbrev E (k : ℂ) := pivotEvaluation p (pivotCoordinates p (V k))

private theorem pivotAtZ_eq_zero (A : CubicCoefficients ℂ) (b : Bool) (k : ℂ) :
    E k (pivotEquation A b p) = 0 := by
  have H := eval_pivotPolynomial A b p (V k)
  rw [← eval_pivotFlatten] at H
  change E k ((pivotFlatten p) ((pivotFlatten p).symm (pivotEquation A b p))) = _ at H
  rw [AlgEquiv.apply_symm_apply] at H
  rw [H]
  let v := dehomogenizedLift p (V k)
  have hV : v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 4 = 0 := by
    norm_num [v, dehomogenizedLift, V, p]
  rcases hV with ⟨h₁,h₂,h₃,h₄⟩
  cases b
  · change eval v (finiteEquation (A.map C) (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)) = _
    rw [map_finiteEquation]
    simp only [eval_X,h₁,h₂,h₃,h₄]
    simp [finiteEquation, finiteLinear]
  · change eval v (infinityEquation (A.map C) (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)) = _
    rw [map_infinityEquation]
    simp only [eval_X,h₁,h₂,h₃,h₄]
    simp [infinityEquation, infinityLinear]

private def zEvaluation (A : CubicCoefficients ℂ) (b : Bool) (k : ℂ) : PivotDivisorRing A b p →+* ℂ :=
  Ideal.Quotient.lift (Ideal.span {pivotEquation A b p}) (E k) (by
    change Ideal.span {pivotEquation A b p} ≤ RingHom.ker (E k)
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact pivotAtZ_eq_zero A b k)

/-- The same point in the projective chart of the homogeneous quotient. -/
def cubicChartZPoint (A : CubicCoefficients ℂ) (b : Bool) (k : ℂ) :
    Spec (.of ℂ) ⟶ chartDivisorScheme A b :=
  Spec.map (CommRingCat.ofHom (zEvaluation A b k)) ≫ divisorPivotBaseChart A b p

theorem nonempty_cubicPivotZSpec (A : CubicCoefficients ℂ) (b : Bool) :
    Nonempty (↥(Spec (.of (PivotDivisorRing A b (4 : Fin 5))))) :=
  ⟨Spec.map (CommRingCat.ofHom (zEvaluation A b 0)) (IsLocalRing.closedPoint ℂ)⟩

theorem cubicChartZPoint_over (A : CubicCoefficients ℂ) (b : Bool) (k : ℂ) :
    cubicChartZPoint A b k ≫ chartDivisorInclusion A b ≫ projectiveStructure chartBase =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom k)) := by
  unfold cubicChartZPoint
  rw [Category.assoc, divisorPivotBaseChart_over, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change E k (C a) = Polynomial.eval k a
  simp [E, pivotEvaluation, pivotCoordinates, V, baseCoord]

#print axioms cubicChartZPoint_over

end
end MumfordUpstream.CubicCompactPivotChart
