import MumfordUpstream.CubicChartCoefficientPullback
import MumfordUpstream.CubicChartNumeratorOverlap

/-! # Scalar transitions for the actual double-pole numerator -/

namespace MumfordUpstream.CubicAmbientTopology

open TopologicalSpace Set
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped ContDiff Manifold

noncomputable section

private abbrev chartWhole (a : AmbientChartIndex) := chartPreimageOpen a ⊤

theorem globalChartTopCoefficient_pullback (a b : AmbientChartIndex) (k : ℕ) (S : Set CompactAmbient)
    (form : GloballyRepresentedPoleForms 5 k S) (x : transitionOpen a b) (v : Fin 5 → AmbientModel) :
    globalChartNumeratorValue b 5 k S form (fun i => fderiv ℂ (chartTransition a b) x.val (v i))
      (chartTransition a b x.val) = (ambientDefiningFactor a b x.val) ^ k *
        globalChartNumeratorValue a 5 k S form v x.val := by
  let U := transitionOpen a b
  let h : U ≤ chartWhole a := fun _ _ => trivial
  have hf : DifferentiableAt ℂ (chartTransition a b) x.val := by
    exact ((ambientAnalyticChart_transition_contDiffOn a b 1 x.val x.property).contDiffAt
      (U.isOpen.mem_nhds x.property)).differentiableAt (by norm_num)
  have he := congrArg (fun f : Holomorphic.DeRhamComplex.forms AmbientModel U 5 =>
    (holomorphicChartCoefficients U 5 f).val x v) (globalChartNumerator_overlap a b 5 k S form)
  rw [holomorphicChartCoefficients_pullback (transitionOnOpen a b) (transitionOnOpen_contMDiff a b)
    (chartTransition a b) (fun _ => rfl) 5 _ x hf v, holomorphicChartCoefficients_function_smul,
    holomorphicChartCoefficients_restrict h] at he
  change globalChartNumeratorValue b 5 k S form (fun i => fderiv ℝ (chartTransition a b) x.val (v i))
    (chartTransition a b x.val) = (ambientDefiningFactor a b x.val) ^ k *
      globalChartNumeratorValue a 5 k S form v x.val at he
  rw [(hf.hasFDerivAt.restrictScalars ℝ).fderiv] at he
  exact he

/-- In degree five the actual chart numerator transforms by the determinant
of the holomorphic coordinate change and the specified power of the defining factor. -/
theorem globalChartTopCoefficient_transition (a b : AmbientChartIndex) (k : ℕ) (S : Set CompactAmbient)
    (form : GloballyRepresentedPoleForms 5 k S) (x : transitionOpen a b) :
    globalChartNumeratorValue b 5 k S form coordinateBasis (chartTransition a b x.val) *
      (Matrix.of (fun i => fderiv ℂ (chartTransition a b) x.val (coordinateBasis i))).det =
        (ambientDefiningFactor a b x.val) ^ k * globalChartNumeratorValue a 5 k S form coordinateBasis x.val := by
  have he := globalChartTopCoefficient_pullback a b k S form x coordinateBasis
  rwa [globalChartNumeratorValue_top] at he

#print axioms globalChartTopCoefficient_transition

end

end MumfordUpstream.CubicAmbientTopology
