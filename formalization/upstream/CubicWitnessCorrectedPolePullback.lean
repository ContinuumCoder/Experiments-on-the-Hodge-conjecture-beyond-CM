import MumfordUpstream.CubicWitnessCorrectionVolume
import MumfordUpstream.CubicWitnessCorrectionJet
import MumfordUpstream.CubicWitnessCorrectedEquation

/-! The actual algebraic double pole pulls back to its polynomial
representative on the normalized Newton chart. -/

namespace MumfordUpstream.CubicAmbientTopology

open Matrix Metric MvPolynomial Set TopologicalSpace
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAnalyticJets
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section
set_option maxHeartbeats 4100000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)

def witnessCorrectedPoleNumerator (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ) (N : OddNumerator ℂ) :
    MvPolynomial NewtonVariable ℂ :=
  C (witnessCorrectedVolumeFactor / (150 : ℂ)^2) *
    correctedFinitePoleNumerator (witnessRows ℂ) 8 h₀ h₁ hA hdet j D
      (witnessOddAffineNumerator N (actualFramedCenter (witnessRows ℂ) 8 j))

def witnessCorrectedPoleMap (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ) (ε : ℝ)
    (V : Opens AmbientModel)
    (hV : ∀ x : AmbientModel, sphereBoxCoordinateToNewton x ∈ ball 0 ε →
      witnessCorrectedChart h₀ h₁ hA hdet j D x ∈ V) :
    sphereBoxDeletedBall (witnessCorrectedEquation h₀ h₁ hA hdet j D) ε → ↥(V ⊓ affineComplement finiteEChart) :=
  fun x => ⟨witnessCorrectedChart h₀ h₁ hA hdet j D x.val,hV x.val x.property.1,by
    change ambientDefiningFunction finiteEChart (witnessCorrectedChart h₀ h₁ hA hdet j D x.val) ≠ 0
    rw [witnessCorrectedChart_equation]
    exact mul_ne_zero (by norm_num) x.property.2⟩

theorem witnessCorrectedPoleMap_contMDiff (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ) (ε : ℝ)
    (V : Opens AmbientModel)
    (hV : ∀ x : AmbientModel, sphereBoxCoordinateToNewton x ∈ ball 0 ε →
      witnessCorrectedChart h₀ h₁ hA hdet j D x ∈ V) :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (witnessCorrectedPoleMap h₀ h₁ hA hdet j D ε V hV) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (witnessCorrectedChart_contDiff h₀ h₁ hA hdet j D).contMDiff.comp contMDiff_subtype_val

/-- The ordinary holomorphic pullback has exactly the normalized
polynomial numerator used in the native sphere integrations. -/
theorem witnessCorrectedPole_pullback (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ) (ε : ℝ)
    (V : Opens AmbientModel)
    (hV : ∀ x : AmbientModel, sphereBoxCoordinateToNewton x ∈ ball 0 ε →
      witnessCorrectedChart h₀ h₁ hA hdet j D x ∈ V)
    (w : WitnessGlobalDoublePoleForms) (N : OddNumerator ℂ)
    (hN : ∀ h v, (actualDoublePoleNumeratorCharts singularSupport w).finite (h,v) =
      v 0 * N.A.eval h + v 3 * N.B.eval h + v 1 * N.C.eval h + v 2 * N.D.eval h) :
    let F := witnessCorrectedEquation h₀ h₁ hA hdet j D
    let M := witnessCorrectedPoleNumerator h₀ h₁ hA hdet j D N
    let g := witnessCorrectedPoleMap h₀ h₁ hA hdet j D ε V hV
    Holomorphic.HolomorphicPullback.pullback g (witnessCorrectedPoleMap_contMDiff h₀ h₁ hA hdet j D ε V hV) 5
      (witnessDoublePoleChartForm finiteEChart V w) =
    scalarCoordinateHolomorphicForm (sphereBoxDeletedBall F ε) (sphereBoxPoleFunction F M)
      (sphereBoxPoleFunction_smooth F M ε) := by
  let F := witnessCorrectedEquation h₀ h₁ hA hdet j D
  let M := witnessCorrectedPoleNumerator h₀ h₁ hA hdet j D N
  let U := sphereBoxDeletedBall F ε
  let g := witnessCorrectedPoleMap h₀ h₁ hA hdet j D ε V hV
  let K := witnessCorrectedChart h₀ h₁ hA hdet j D
  let hg := witnessCorrectedPoleMap_contMDiff h₀ h₁ hA hdet j D ε V hV
  change Holomorphic.HolomorphicPullback.pullback g hg 5 (witnessDoublePoleChartForm finiteEChart V w) = _
  apply (Holomorphic.CoefficientMem.holomorphicCoefficientsEquivForms U 5).symm.injective
  apply Subtype.ext
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  have hK := (witnessCorrectedChart_contDiff h₀ h₁ hA hdet j D).differentiable (by simp) x.val
  change (holomorphicChartCoefficients U 5 (Holomorphic.HolomorphicPullback.pullback g hg 5
    (witnessDoublePoleChartForm finiteEChart V w))).val x v = _
  rw [holomorphicChartCoefficients_pullback g hg K (fun _ => rfl) 5 _ x hK,
    witnessDoublePoleChart_coefficients finiteEChart V w (normalizedPatchFrame 0)]
  change (globalChartNumeratorValue finiteEChart 5 2 singularSupport w (normalizedPatchFrame 0) (K x.val) /
    (ambientDefiningFunction finiteEChart (K x.val))^2) *
      (normalizedPatchFrame 0).det (fun i => fderiv ℝ K x.val (v i)) = _
  let y := sphereBoxCoordinateToNewton x.val
  let Z := movingSphereTubeChart (witnessRows ℂ) 8 h₀ h₁ hA hdet j D y
  let P := correctedFiniteCoordinates (witnessRows ℂ) 8 h₀ h₁ hA hdet j D
  let A := witnessOddAffineNumerator N (actualFramedCenter (witnessRows ℂ) 8 j)
  let J := eval (y ∘ correctedCoordinateToNewton) (polynomialChartJacobian P)
  have hA' : globalChartNumeratorValue finiteEChart 5 2 singularSupport w (normalizedPatchFrame 0) (K x.val) =
      eval Z A := witnessOddAffineNumerator_represents w N hN _ _
  have hF : ambientDefiningFunction finiteEChart (K x.val) = (150 : ℂ) * eval y F :=
    witnessCorrectedChart_equation h₀ h₁ hA hdet j D x.val
  have hJ : (normalizedPatchFrame 0).det (fun i => fderiv ℝ K x.val (v i)) =
      witnessCorrectedVolumeFactor * J * (Matrix.of v).det :=
    witnessCorrectedChart_volume h₀ h₁ hA hdet j D x.val v
  have hM : eval y M = (witnessCorrectedVolumeFactor / (150 : ℂ)^2) * (eval Z A * J) := by
    show eval y (C _ * correctedFinitePoleNumerator _ _ _ _ _ _ _ _ A) = _
    rw [map_mul,eval_C,correctedFinitePoleNumerator_eval,← polynomialChartJacobian_eval]
  rw [hA',hF,hJ]
  change _ = (Holomorphic.CoefficientMem.formToHolomorphicCoefficients U 5
    (scalarCoordinateHolomorphicForm U (sphereBoxPoleFunction F M) (sphereBoxPoleFunction_smooth F M ε))).val x v
  unfold scalarCoordinateHolomorphicForm
  rw [Holomorphic.CoefficientMem.formToCoefficients_coefficientsToForm]
  change _ = (eval y M / (eval y F)^2) * complexCoordinateVolume 5 v
  rw [complexCoordinateVolume_apply,hM]
  have hz : eval y F ≠ 0 := x.property.2
  field_simp [hz]
  <;> ring

#print axioms witnessCorrectedPole_pullback

end
end MumfordUpstream.CubicAmbientTopology
