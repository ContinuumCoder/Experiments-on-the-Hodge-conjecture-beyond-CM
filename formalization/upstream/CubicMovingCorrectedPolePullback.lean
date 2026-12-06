import MumfordUpstream.CubicWitnessCorrectedPolePullback
import MumfordUpstream.CubicMovingSaitoGeometry

/-! Change of coordinates for the actual moving finite chart and its
double-pole top forms. -/

namespace MumfordUpstream.CubicAmbientTopology

open Matrix Metric MvPolynomial Set TopologicalSpace
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAnalyticJets
open MumfordUpstream.ProjectiveHypersurfaceFilteredPoles
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section
set_option maxHeartbeats 4100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable (q : CubicPlaneParameter)
  (h₀ : q.rows.entries 0 2 ≠ 0) (h₁ : q.rows.entries 1 2 ≠ 0) (hA : (coefficients q.rows q.2).a5Base ≠ 0)
  (hdet : sectionChartEvaluation q.rows q.2 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ)

abbrev movingCorrectedEquation : MvPolynomial NewtonVariable ℂ :=
  X NewtonVariable.z ^ 2 + rename branchToNewton
    (branchCorrection D (actualFramedBranchEquation q.rows q.2 h₀ h₁ hA hdet j))

def movingCorrectedPoleNumerator (N : MvPolynomial (Fin 5) ℂ) : MvPolynomial NewtonVariable ℂ :=
  C witnessCorrectedVolumeFactor * correctedFinitePoleNumerator q.rows q.2 h₀ h₁ hA hdet j D N

private abbrev K := movingCorrectedChart q.rows q.2 h₀ h₁ hA hdet j D
private abbrev T := divisorChartComplement (movingCubicDivisorAtlas q) finiteEChart
private abbrev F := movingCorrectedEquation q h₀ h₁ hA hdet j D

variable (ε : ℝ) (V : Opens AmbientModel)
  (hV : ∀ x : AmbientModel, sphereBoxCoordinateToNewton x ∈ ball 0 ε →
      K q h₀ h₁ hA hdet j D x ∈ V)

def movingCorrectedPoleMap : sphereBoxDeletedBall (F q h₀ h₁ hA hdet j D) ε →
    ↥(V ⊓ T q) :=
  fun x => ⟨K q h₀ h₁ hA hdet j D x.val,hV x.val x.property.1,by
    change cubicAnalyticEquation (coefficients q.rows q.2) finiteEChart (K q h₀ h₁ hA hdet j D x.val) ≠ 0
    rw [movingCorrectedChart_equation]
    exact x.property.2⟩

theorem movingCorrectedPoleMap_contMDiff :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞
      (movingCorrectedPoleMap q h₀ h₁ hA hdet j D ε V hV) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (movingCorrectedChart_contDiff q.rows q.2 h₀ h₁ hA hdet j D).contMDiff.comp contMDiff_subtype_val

/-- A moving-chart form with its stated polynomial numerator pulls
back to the exact normalized polynomial pole used by the jet tests. -/
theorem movingCorrectedPole_pullback
    (form : Holomorphic.DeRhamComplex.forms AmbientModel (↥(V ⊓ T q)) 5)
    (N : MvPolynomial (Fin 5) ℂ)
    (hN : ∀ (x : ↥(V ⊓ T q)) (v : Fin 5 → AmbientModel),
      (holomorphicChartCoefficients _ 5 form).val x v =
        (eval ((witnessAffineToAmbientModel.symm x.val) - actualFramedCenter q.rows q.2 j) N /
          (cubicAnalyticEquation (coefficients q.rows q.2) finiteEChart x.val)^2) * (normalizedPatchFrame 0).det v) :
    let F := F q h₀ h₁ hA hdet j D
    let M := movingCorrectedPoleNumerator q h₀ h₁ hA hdet j D N
    let U := sphereBoxDeletedBall F ε
    let g := movingCorrectedPoleMap q h₀ h₁ hA hdet j D ε V hV
    Holomorphic.HolomorphicPullback.pullback g (movingCorrectedPoleMap_contMDiff q h₀ h₁ hA hdet j D ε V hV) 5 form =
      scalarCoordinateHolomorphicForm U (sphereBoxPoleFunction F M) (sphereBoxPoleFunction_smooth F M ε) := by
  let F := F q h₀ h₁ hA hdet j D
  let M := movingCorrectedPoleNumerator q h₀ h₁ hA hdet j D N
  let U := sphereBoxDeletedBall F ε
  let g := movingCorrectedPoleMap q h₀ h₁ hA hdet j D ε V hV
  let K := K q h₀ h₁ hA hdet j D
  let hg := movingCorrectedPoleMap_contMDiff q h₀ h₁ hA hdet j D ε V hV
  change Holomorphic.HolomorphicPullback.pullback g hg 5 form = _
  apply (Holomorphic.CoefficientMem.holomorphicCoefficientsEquivForms U 5).symm.injective
  apply Subtype.ext
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  have hK := (movingCorrectedChart_contDiff q.rows q.2 h₀ h₁ hA hdet j D).differentiable (by simp) x.val
  change (holomorphicChartCoefficients U 5 (Holomorphic.HolomorphicPullback.pullback g hg 5 form)).val x v = _
  rw [holomorphicChartCoefficients_pullback g hg K (fun _ => rfl) 5 _ x hK,hN]
  change (eval (witnessAffineToAmbientModel.symm (K x.val) - actualFramedCenter q.rows q.2 j) N /
    (cubicAnalyticEquation (coefficients q.rows q.2) finiteEChart (K x.val))^2) *
      (normalizedPatchFrame 0).det (fun i => fderiv ℝ K x.val (v i)) = _
  let y := sphereBoxCoordinateToNewton x.val
  let Z := movingSphereTubeChart q.rows q.2 h₀ h₁ hA hdet j D y
  let P := correctedFiniteCoordinates q.rows q.2 h₀ h₁ hA hdet j D
  let J := eval (y ∘ correctedCoordinateToNewton) (polynomialChartJacobian P)
  have hA' : witnessAffineToAmbientModel.symm (K x.val) - actualFramedCenter q.rows q.2 j = Z := by
    change witnessAffineToAmbientModel.symm (witnessAffineToAmbientModel (actualFramedCenter q.rows q.2 j + Z)) -
      actualFramedCenter q.rows q.2 j = Z
    rw [ContinuousLinearEquiv.symm_apply_apply,add_sub_cancel_left]
  have hF : cubicAnalyticEquation (coefficients q.rows q.2) finiteEChart (K x.val) = eval y F :=
    movingCorrectedChart_equation q.rows q.2 h₀ h₁ hA hdet j D x.val
  have hJ : (normalizedPatchFrame 0).det (fun i => fderiv ℝ K x.val (v i)) =
      witnessCorrectedVolumeFactor * J * (Matrix.of v).det :=
    movingCorrectedChart_volume q.rows q.2 h₀ h₁ hA hdet j D x.val v
  have hM : eval y M = witnessCorrectedVolumeFactor * (eval Z N * J) := by
    show eval y (C _ * correctedFinitePoleNumerator _ _ _ _ _ _ _ _ N) = _
    rw [map_mul,eval_C,correctedFinitePoleNumerator_eval,← polynomialChartJacobian_eval]
  rw [hA',hF,hJ]
  change _ = (Holomorphic.CoefficientMem.formToHolomorphicCoefficients U 5
    (scalarCoordinateHolomorphicForm U (sphereBoxPoleFunction F M) (sphereBoxPoleFunction_smooth F M ε))).val x v
  unfold scalarCoordinateHolomorphicForm
  rw [Holomorphic.CoefficientMem.formToCoefficients_coefficientsToForm]
  change _ = (eval y M / (eval y F)^2) * complexCoordinateVolume 5 v
  rw [complexCoordinateVolume_apply,hM]
  ring

#print axioms movingCorrectedPole_pullback

end
end MumfordUpstream.CubicAmbientTopology
