import MumfordUpstream.CubicConstrainedAnalyticPoleFrame
import MumfordUpstream.CubicSphereBoxHolomorphicPole
import MumfordUpstream.CubicActualPointPoleMaps
import MumfordUpstream.CubicWitnessSingularPoints

/-! A finite affine polynomial numerator, expressed in the ordered
witness coordinates, gives an actual constrained holomorphic pole. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace MvPolynomial Set
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open CubicProjectiveTopology CubicAnalyticJets
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2950000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

def witnessFiniteAnalyticOpen : Opens CompactAmbient :=
  ⟨(ambientAnalyticChart finiteEChart).source,(ambientAnalyticChart finiteEChart).open_source⟩

theorem witnessAnalyticChart_exactCentre (j : Fin 2) :
    ambientChartParametrization finiteEChart
      (witnessAffineToAmbientModel (actualFramedCenter (witnessRows ℂ) 8 j)) = compactWitnessAmbientSingularPoint j := by
  rw [witnessCenter_eq]
  fin_cases j
  · exact witnessAffine_chart_matches_embedding witnessAffinePoint0
  · exact witnessAffine_chart_matches_embedding witnessAffinePoint1

theorem singularSupport_subset_witnessFiniteAnalyticOpen : singularSupport ⊆ (witnessFiniteAnalyticOpen : Set CompactAmbient) := by
  rintro _ ⟨w,hw,rfl⟩
  have h : ∃ j : Fin 2, w = compactWitnessSingularPoint j := by
    have h : w = compactWitnessPoint0 ∨ w = compactWitnessPoint1 := by
      simpa only [compactWitnessPoints,mem_insert_iff,mem_singleton_iff] using hw
    exact h.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
  obtain ⟨j,rfl⟩ := h
  change compactWitnessAmbientSingularPoint j ∈ (ambientAnalyticChart finiteEChart).source
  rw [← witnessAnalyticChart_exactCentre,← ambientAnalyticChart_symm_apply]
  exact (ambientAnalyticChart finiteEChart).map_target (by rw [ambientAnalyticChart_target]; trivial)

private theorem polynomialEvaluation_contDiff (P : MvPolynomial (Fin 5) ℂ) :
    ContDiff ℂ ∞ (fun x : Fin 5 → ℂ => eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (contDiff_const : ContDiff ℂ ∞ (fun _ : Fin 5 → ℂ => a))
  | add P Q hP hQ => simpa only [map_add] using hP.add hQ
  | mul_X P i hP =>
    have hi : ContDiff ℂ ∞ (fun x : Fin 5 → ℂ => x i) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) i).contDiff
    simpa only [map_mul,eval_X] using hP.mul hi

private abbrev U := chartPreimageOpen finiteEChart witnessFiniteAnalyticOpen

/-- The fixed equation of the analytic atlas is 150 times the
algebraic equation. The squared factor keeps the fraction unchanged. -/
def witnessFinitePoleAnalyticScalar (P : MvPolynomial (Fin 5) ℂ) (x : AmbientModel) : ℂ :=
  (150 : ℂ)^2 * (LinearMap.det witnessAffineToAmbientModel.symm.toLinearEquiv.toLinearMap) *
    eval (witnessAffineToAmbientModel.symm x) P

private theorem witnessFinitePoleAnalyticScalar_contDiff (P : MvPolynomial (Fin 5) ℂ) :
    ContDiff ℂ ∞ (witnessFinitePoleAnalyticScalar P) :=
  contDiff_const.mul ((polynomialEvaluation_contDiff P).comp witnessAffineToAmbientModel.symm.contDiff)

def witnessFinitePoleAnalyticNumerator (P : MvPolynomial (Fin 5) ℂ)
    (hP : ∀ j : Fin 2, eval (actualFramedCenter (witnessRows ℂ) 8 j) P = 0) :
    vanishingFormsOnOpen 5 (ambientChartParametrization finiteEChart ⁻¹' singularSupport) U := by
  let w := scalarCoordinateHolomorphicForm U (witnessFinitePoleAnalyticScalar P)
    (witnessFinitePoleAnalyticScalar_contDiff P).contDiffOn
  refine ⟨w,?_⟩
  rintro x ⟨z,hz,hx⟩
  have h : ∃ j : Fin 2, z = compactWitnessSingularPoint j := by
    have h : z = compactWitnessPoint0 ∨ z = compactWitnessPoint1 := by
      simpa only [compactWitnessPoints,mem_insert_iff,mem_singleton_iff] using hz
    exact h.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
  obtain ⟨j,rfl⟩ := h
  have hx' : x.val = witnessAffineToAmbientModel (actualFramedCenter (witnessRows ℂ) 8 j) :=
    (ambientChartParametrization_isOpenEmbedding finiteEChart).injective
      (hx.symm.trans (witnessAnalyticChart_exactCentre j).symm)
  have hs : witnessFinitePoleAnalyticScalar P x.val = 0 := by
    rw [witnessFinitePoleAnalyticScalar,hx',ContinuousLinearEquiv.symm_apply_apply,hP,mul_zero]
  apply ContinuousAlternatingMap.ext
  intro v
  exact (scalarCoordinateHolomorphicForm_eval U _ _ x v).trans (by rw [hs,zero_mul]; rfl)

/-- The finite polynomial supplies a literal constrained section
of the analytic double-pole term in the chart used for both germs. -/
def witnessFiniteAnalyticDoublePoleFromPolynomial (P : MvPolynomial (Fin 5) ℂ)
    (hP : ∀ j : Fin 2, eval (actualFramedCenter (witnessRows ℂ) 8 j) P = 0) :
    ambientPoleFormsOnOpen 5 2 singularSupport witnessFiniteAnalyticOpen :=
  localConstrainedPoleFromNumerator finiteEChart witnessFiniteAnalyticOpen le_rfl 5 2 singularSupport
    (witnessFinitePoleAnalyticNumerator P hP)

#print axioms witnessFiniteAnalyticDoublePoleFromPolynomial

end
end MumfordUpstream.CubicAmbientTopology
