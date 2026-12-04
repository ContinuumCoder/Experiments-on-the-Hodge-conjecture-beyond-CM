import MumfordUpstream.CubicLocalPoleIntegration
import MumfordUpstream.CubicChartCoefficientPullback
import MumfordUpstream.CubicMovingAmbientChart

/-! Scalar coefficients of the actual finite-chart holomorphic pole.
The polynomial for an odd global numerator is used pointwise. -/

namespace MumfordUpstream.CubicAmbientTopology

open TopologicalSpace Set MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAnalyticJets
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private def oddAffineOrder : Fin 5 ≃ Fin 5 := (Equiv.swap 1 2).trans (Equiv.swap 2 3)

/-- Present the translated numerator in the affine order `h,b,f,X,z`. -/
def witnessOddAffineNumerator (N : OddNumerator ℂ) (a : WitnessAffineCoordinates) : MvPolynomial (Fin 5) ℂ :=
  rename oddAffineOrder (N.translatedPolynomial (a 0) (a 3) (a 1) (a 2))

theorem witnessOddAffineNumerator_eval (N : OddNumerator ℂ) (a x : WitnessAffineCoordinates) :
    eval x (witnessOddAffineNumerator N a) =
      (N.numerator ((a+x) 3) ((a+x) 1) ((a+x) 2)).eval ((a+x) 0) := by
  rw [witnessOddAffineNumerator,eval_rename]
  have h₀ : oddAffineOrder 0 = 0 := by decide
  have h₁ : oddAffineOrder 1 = 3 := by decide
  have h₂ : oddAffineOrder 2 = 1 := by decide
  have h₃ : oddAffineOrder 3 = 2 := by decide
  simp [OddNumerator.translatedPolynomial,OddNumerator.numerator,OddNumerator.A,OddNumerator.B,
    OddNumerator.C,OddNumerator.D,h₀,h₁,h₂,h₃]

theorem witnessOddAffineNumerator_germ (N : OddNumerator ℂ) (a : WitnessAffineCoordinates) :
    polynomialGerm 5 (witnessOddAffineNumerator N a) = analyticNumerator N (a 0) (a 3) (a 1) (a 2) := rfl

theorem witnessOddAffineNumerator_represents (w : WitnessGlobalDoublePoleForms) (N : OddNumerator ℂ)
    (hN : ∀ h v, (actualDoublePoleNumeratorCharts singularSupport w).finite (h,v) =
      v 0 * N.A.eval h + v 3 * N.B.eval h + v 1 * N.C.eval h + v 2 * N.D.eval h)
    (a x : WitnessAffineCoordinates) :
    globalChartNumeratorValue finiteEChart 5 2 singularSupport w (normalizedPatchFrame 0)
      (witnessAffineToAmbientModel (a+x)) = eval x (witnessOddAffineNumerator N a) := by
  rw [actualPoleNumeratorValue_eq singularSupport w N hN,witnessOddAffineNumerator_eval]

/-- On any open part of the affine chart the actual pulled-back pole
is the cleared numerator divided by the square of the affine equation. -/
theorem witnessDoublePoleChart_coefficients (a : AmbientChartIndex) (V : Opens AmbientModel)
    (w : WitnessGlobalDoublePoleForms) (e : Module.Basis (Fin 5) ℂ AmbientModel)
    (x : ↥(V ⊓ affineComplement a)) (v : Fin 5 → AmbientModel) :
    (holomorphicChartCoefficients (V ⊓ affineComplement a) 5 (witnessDoublePoleChartForm a V w)).val x v =
      (globalChartNumeratorValue a 5 2 singularSupport w e x.val /
        (ambientDefiningFunction a x.val)^2) * e.det v := by
  let W := chartPreimageOpen a ⊤
  let h : V ≤ W := fun _ _ => trivial
  let ξ := (globalChartNumerator a 5 2 singularSupport w).val
  have he : witnessDoublePoleChartForm a V w = affinePoleOnOpen a 5 2 V (holomorphicOpenRestriction h 5 ξ) := by
    rw [witnessDoublePoleChartForm_eq_polePullback a V h,
      ambientPoleChartPullback_restrictChart a 5 ⊤ h (le_refl W),globalChartNumerator_fraction,
      affinePoleOnOpen_natural a 5 2 h]
  rw [he]
  let C := V ⊓ affineComplement a
  let j : C ≤ V := inf_le_left
  change (holomorphicChartCoefficients C 5 ((reciprocalOnIntersection a V ^ 2) •
    holomorphicOpenRestriction j 5 (holomorphicOpenRestriction h 5 ξ))).val x v = _
  rw [holomorphicChartCoefficients_function_smul,holomorphicChartCoefficients_restrict,
    holomorphicChartCoefficients_restrict]
  change (ambientDefiningFunction a x.val)⁻¹ ^ 2 * globalChartNumeratorValue a 5 2 singularSupport w v x.val = _
  rw [globalChartNumeratorValue_top_of_basis a 2 singularSupport w e v x.val,div_eq_mul_inv,inv_pow]
  ring

#print axioms witnessOddAffineNumerator_represents
#print axioms witnessDoublePoleChart_coefficients

end
end MumfordUpstream.CubicAmbientTopology
