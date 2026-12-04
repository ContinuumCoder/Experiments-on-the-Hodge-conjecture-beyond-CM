import MumfordUpstream.CubicWitnessCommonComplexBase
import MumfordUpstream.CubicWitnessCenterComplexPoints
import MumfordUpstream.CubicWitnessCompactAnalyticDivisor
import MumfordUpstream.CubicAmbientAffinePatchComparison
import MumfordUpstream.CubicProjectiveCoefficientFamily

/-! An actual complex point of the compact witness off the two centers
is a regular point of the analytic projective cubic. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MvPolynomial
open CubicAlgebraicFormsModel CubicAlgebraicDivisorGlobal CubicAlgebraicAmbient
open CubicAmbientTopology CubicProjectiveTopology CubicRelativePurity
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem witnessCompactCenter_analytic_underlying (j : Fin 2) :
    (compactAmbientPointHomeomorph (compactWitnessAmbientSingularPoint j)).left (IsLocalRing.closedPoint ℂ) =
      witnessFiniteAffineEmbedding (witnessFinitePoint j) := by
  let v := actualFramedCenter (witnessRows ℂ) 8 j
  let p := witnessFiniteAmbientEvaluation v
  have hc : IsLocalRing.closedPoint ℂ = witnessComplexBasePoint := by
    apply PrimeSpectrum.ext
    exact IsLocalRing.maximalIdeal_eq_bot
  have hp : p.left witnessComplexBasePoint = witnessFinitePoint j := rfl
  have hp' := (witnessFiniteAmbientAnalyticPatch_center_iff p j).mp hp
  rw [← hp', compactAmbientPointHomeomorph_witnessAffine, hc]
  change witnessFiniteAmbientOpenOver.left (p.left witnessComplexBasePoint) = _
  rw [show witnessFiniteAmbientOpenOver.left = witnessFiniteAffineEmbedding from
    witnessFiniteAmbientAffineIso_embedding, hp]
  rfl

/-- Native complex points off the centers give the analytic regularity
input for the projective gradient criterion. -/
theorem witnessOriginalPoint_analytic_regular
    (w : Spec (.of ℂ) ⟶ cubicDivisorScheme witnessCoefficients)
    (hw : (w ≫ cubicDivisorToAmbient witnessCoefficients) ≫ cubicAmbientToComplex = 𝟙 _)
    (hc : (w ≫ cubicDivisorToAmbient witnessCoefficients) (IsLocalRing.closedPoint ℂ) ∉ witnessCompactPoints) :
    ∃ x : CompactAmbient, x ∈ cubicAnalyticLocus witnessCoefficients ∧
      x ∉ cubicProjectiveJacobianLocus witnessCoefficients ∧
      w ≫ cubicDivisorToAmbient witnessCoefficients = (compactAmbientPointHomeomorph x).left := by
  let p : schemeComplexPoints compactWitnessSchemeOver := Over.homMk w (by
    change w ≫ cubicDivisorToAmbient witnessCoefficients ≫
      (CubicAlgebraicBaseProjection.cubicAmbientProjection ≫ OAI.PiExponent.ProjectiveLine.structureMap ℂ) = _
    rw [← cubicAmbient_structure_eq, ← Category.assoc]
    exact hw)
  let u := compactWitnessPointHomeomorph.symm p
  let z := witnessInclusion u
  have hp : compactWitnessPointHomeomorph u = p := compactWitnessPointHomeomorph.apply_symm_apply p
  have hZ : w ≫ cubicDivisorToAmbient witnessCoefficients = (compactAmbientPointHomeomorph z).left := by
    have H := compactWitnessPointHomeomorph_inclusion u
    rw [hp] at H
    exact congrArg Over.Hom.left H
  refine ⟨z, ?_, ?_, hZ⟩
  · intro a ha
    let y := ambientAnalyticChart a z
    have he : ambientChartParametrization a y = z := by
      rw [← ambientAnalyticChart_symm_apply]
      exact (ambientAnalyticChart a).left_inv ha
    have hF : ambientDefiningFunction a y = 0 := (ambientDefiningFunction_zero_iff a y).mpr
      ⟨u, he.symm⟩
    unfold ambientDefiningFunction at hF
    rw [witness_chartPolynomial_eq, map_mul, eval_C] at hF
    exact (mul_eq_zero.mp hF).resolve_left (by norm_num)
  · intro h
    obtain ⟨x,hx,hxZ⟩ := witness_cubicProjectiveJacobianLocus_subset h
    have hx' : x = compactWitnessPoint0 ∨ x = compactWitnessPoint1 := by
      simpa [compactWitnessPoints] using hx
    have hx'' : ∃ j : Fin 2, compactWitnessSingularPoint j = x := by
      rcases hx' with rfl | rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    obtain ⟨j,rfl⟩ := hx''
    apply hc
    refine ⟨j,?_⟩
    rw [hZ, ← hxZ]
    exact (witnessCompactCenter_analytic_underlying j).symm

#print axioms witnessOriginalPoint_analytic_regular

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient
