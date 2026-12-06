import MumfordUpstream.CubicAnalyticPoleLocalFrame

/-! Numerator vanishing on a marked subset is preserved by the
actual analytic change of pole frame. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Set
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable (a : AmbientChartIndex) (W : Opens CompactAmbient)
  (hw : (W : Set CompactAmbient) ⊆ (ambientAnalyticChart a).source)

private abbrev V (b : AmbientChartIndex) := chartPreimageOpen b W
theorem localNumeratorTransition_vanishes (b : AmbientChartIndex) (p k : ℕ)
    (S : Set CompactAmbient)
    (w : vanishingFormsOnOpen p (ambientChartParametrization a ⁻¹' S) (V W a)) :
    localNumeratorTransition a W hw b p k w.val ∈ vanishingFormsOnOpen p
      (ambientChartParametrization b ⁻¹' S) (V W b) := by
  intro x hx
  let y := localTransition a W hw b x
  have hy : y.val ∈ ambientChartParametrization a ⁻¹' S := by
    change ambientChartParametrization a (ambientAnalyticChart a (ambientChartParametrization b x.val)) ∈ S
    rw [← ambientAnalyticChart_symm_apply]
    rwa [(ambientAnalyticChart a).left_inv (hw x.property)]
  have h := w.property y hy
  have hcoeff (v : Fin p → AmbientModel) :
      (holomorphicChartCoefficients (V W b) p (localNumeratorTransition a W hw b p k w.val)).val x v = 0 := by
    rw [localNumeratorTransition_evaluation]
    have hz (v : Fin p → AmbientModel) :
        (holomorphicChartCoefficients (V W a) p w.val).val y v = 0 := by
      change (OpenEquivalence.smoothOpenManifoldEquiv (V W a) p).symm
        (Holomorphic.DeRhamComplex.inclusion AmbientModel (V W a) p w.val) y v = 0
      rw [OpenEquivalence.smoothOpenManifoldEquiv_symm_apply,h]
      rfl
    rw [hz,mul_zero]
  apply ContinuousAlternatingMap.ext
  intro v
  let e := OpenEquivalence.openTangentEquiv x
  have hx' := hcoeff (fun i => e (v i))
  change (OpenEquivalence.smoothOpenManifoldEquiv (V W b) p).symm
    (Holomorphic.DeRhamComplex.inclusion AmbientModel (V W b) p
      (localNumeratorTransition a W hw b p k w.val)) x (fun i => e (v i)) = 0 at hx'
  rw [OpenEquivalence.smoothOpenManifoldEquiv_symm_apply] at hx'
  let f := (Holomorphic.DeRhamComplex.inclusion AmbientModel (V W b) p
    (localNumeratorTransition a W hw b p k w.val)) x
  change f (fun i => e.symm (e (v i))) = 0 at hx'
  rw [show (fun i => e.symm (e (v i))) = v from funext (fun i => e.symm_apply_apply (v i))] at hx'
  exact hx'

/-- A numerator satisfying the marked point conditions gives a
section of the constrained pole sheaf on the actual affine open. -/
def localConstrainedPoleFromNumerator (p k : ℕ) (S : Set CompactAmbient)
    (w : vanishingFormsOnOpen p (ambientChartParametrization a ⁻¹' S) (V W a)) :
    ambientPoleFormsOnOpen p k S W := by
  let z := localPoleFromNumerator a W hw p k w.val
  refine ⟨z.val,?_⟩
  intro b x hx
  let B := V W b
  let h := localNumeratorTransition_vanishes a W hw b p k S w
  refine ⟨⟨B,hx,le_rfl,⟨localNumeratorTransition a W hw b p k w.val,h⟩,?_⟩⟩
  exact localPoleFromNumerator_other_chart_fraction a W hw b p k w.val

#print axioms localConstrainedPoleFromNumerator

end
end MumfordUpstream.CubicAmbientTopology
