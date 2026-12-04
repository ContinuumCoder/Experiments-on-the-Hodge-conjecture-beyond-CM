import MumfordUpstream.CubicSphereBoxTopForm
import MumfordUpstream.CubicAnalyticCharts
import Mumford.CubicComplexWitness

/-! Specialize the actual smooth tube to the two compact witness
singularities used to compute the paper's double-pole jets. -/

namespace MumfordUpstream.CubicAnalyticJets

open Metric MvPolynomial Set
open Mumford.Cubic Mumford.CubicDivisorTransition Mumford.CubicPlaneConfiguration
open OAI.AlgebraicTopology.DeRham.Comparison.ManifoldCubeIntegration

noncomputable section
set_option maxHeartbeats 1200000

/-- The two local polynomials obtained from the moving chart agree
pointwise with the normalized polynomials used for the witness germs. -/
theorem witness_unframedMovingEquation_eval (j : Fin 2) (v : Coordinates 5) :
    eval v (unframedMovingEquation (witnessRows ℂ) 8 j) =
      eval v (if j = 0 then normalizedLocalChart0 ℂ else normalizedLocalChart1 ℂ) := by
  have hCoefficients (A : CubicCoefficients ℂ) : (A.map C).map (eval v) = A := by
    cases A
    simp [CubicCoefficients.map, LinearCoefficients.map]
  have hRoot : framedSecondSectionRoot (witnessRows ℂ) 8 = -5 := by
    norm_num [framedSecondSectionRoot, coefficients, witnessRows, uCoefficients]
  rw [unframedMovingEquation, map_finiteEquation, hCoefficients]
  simp only [map_add, eval_C, eval_X, map_one]
  have hPoint0 (s b f x z : ℂ) :
      finiteEquation (coefficients (witnessRows ℂ) 8) s 1 b f x z =
        (150 : ℂ)⁻¹ * scaledCubicEquation s 1 b f x z := by
    norm_num [finiteEquation, finiteLinear, coefficients, witnessRows, uCoefficients,
      vCoefficients, a6Coefficients, jCoefficients, scaledCubicEquation]
    ring
  rw [hPoint0]
  fin_cases j <;>
    norm_num [actualFramedCenter, hRoot, secondSectionCoordinates, normalizedLocalChart0,
      normalizedLocalChart1, localChartEquation0, localChartEquation1, scaledCubicEquation, Fin.ext_iff] <;>
    ring

/-- Both witness equations have actual smooth cubes on all sufficiently
small radial circles in each prescribed ball, with cancelling faces. -/
theorem witness_exists_sphereBox (j : Fin 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ η : ℝ, 0 < η → η < B →
      ∃ σ : SmoothManifoldCube (Coordinates 5)
          (unframedMovingBallComplement (witnessRows ℂ) 8 j ε) 5,
        ∀ i : Fin 5, manifoldCubeFace σ i 1 = manifoldCubeFace σ i 0 ∨
          (IsDegenerateManifoldCube (manifoldCubeFace σ i 1) ∧
           IsDegenerateManifoldCube (manifoldCubeFace σ i 0)) := by
  obtain ⟨h₀,h₁,hA,hdet,hOpen⟩ := witness_complex_mem_configurationNewtonOpen
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hBox⟩ :=
    unframedMoving_exists_sphereBox (witnessRows ℂ) 8 h₀ h₁ hA hdet hOpen j
  obtain ⟨B,hB,hTube⟩ := hBox ε hε
  refine ⟨B,hB,fun η hη hηB => ?_⟩
  obtain ⟨σ,_,hFaces⟩ := hTube η hη hηB
  exact ⟨σ,hFaces⟩

#print axioms witness_unframedMovingEquation_eval
#print axioms witness_exists_sphereBox

end
end MumfordUpstream.CubicAnalyticJets
