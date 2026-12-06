import MumfordUpstream.NormalChartHorizontalDerivative
import OAI.AlgebraicGeometry.Comparison.Betti.Open.ManifoldPurity
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.DeRhamComplex

/-! Comparison of analytic coefficient forms and the native holomorphic
de Rham complex on an actual complex coordinate open. -/

namespace MumfordUpstream.LogarithmicMeridian

open ContinuousAlternatingMap TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

private abbrev Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (q : ℕ) :=
  E [⋀^Fin q]→L[ℂ] ℂ
private abbrev realForm (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℕ) :=
  E [⋀^Fin q]→L[ℝ] ℂ

theorem extDeriv_restrictComplexFormScalars (q : ℕ) {a : E → Form E q} {x : E}
    (ha : DifferentiableAt ℂ a x) :
    extDeriv (fun y => (a y).restrictScalars ℝ) x = (extDeriv a x).restrictScalars ℝ := by
  let L : Form E q →L[ℝ] realForm E q :=
    (ContinuousAlternatingMap.restrictScalarsLI (𝕜 := ℂ) (E := E) (F := ℂ) ℝ).toContinuousLinearMap
  have hd : fderiv ℝ (fun y => (a y).restrictScalars ℝ) x =
      L.comp ((fderiv ℂ a x).restrictScalars ℝ) :=
    (L.hasFDerivAt.comp x (ha.hasFDerivAt.restrictScalars ℝ)).fderiv
  ext v
  change extDeriv (fun y => (a y).restrictScalars ℝ) x v = extDeriv a x v
  rw [extDeriv,extDeriv,hd]
  simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply,ContinuousLinearMap.comp_apply]
  apply Finset.sum_congr rfl
  exact fun _ _ => rfl

/-- The actual real smooth form on the coordinate open obtained by
forgetting scalars from an analytic complex coefficient field. -/
def analyticChartSmoothForm (U : Opens E) (q : ℕ) (a : E → Form E q)
    (ha : AnalyticOnNhd ℂ a U) : OpenD.SmoothOpenForm U q := by
  let L : Form E q →L[ℝ] realForm E q :=
    (ContinuousAlternatingMap.restrictScalarsLI (𝕜 := ℂ) (E := E) (F := ℂ) ℝ).toContinuousLinearMap
  have hs : ContDiffOn ℂ ∞ a U := ha.contDiffOn U.isOpen.uniqueDiffOn
  exact OpenD.SmoothOpenForm.ofRaw U (fun x => (a x).restrictScalars ℝ)
    (L.contDiff.comp_contDiffOn (hs.restrict_scalars ℝ))

theorem analyticChartSmoothForm_d (U : Opens E) (q : ℕ) (a : E → Form E q)
    (ha : AnalyticOnNhd ℂ a U) :
    OpenD.SmoothOpenForm.d (analyticChartSmoothForm U q a ha) =
      analyticChartSmoothForm U (q+1) (extDeriv a) (fun _ hx => analyticAt_extDeriv (ha _ hx)) := by
  apply OpenD.SmoothOpenForm.ext
  intro x
  rw [analyticChartSmoothForm,OpenD.SmoothOpenForm.d_ofRaw_apply]
  exact extDeriv_restrictComplexFormScalars q (ha x x.property).differentiableAt

private theorem restrictedCovector_pure (q : ℕ) (a : Form E q) :
    Bidegree.HasBidegree E q 0 (a.restrictScalars ℝ) := by
  intro z v
  change a (fun i => (z : ℂ) • v i) = Bidegree.bidegreeCharacter q 0 z * a v
  rw [a.map_smul_univ]
  simp [Bidegree.bidegreeCharacter]

/-- Analytic coefficient fields induce the actual native holomorphic
forms on a complex open, via the ordinary real de Rham inclusion. -/
def analyticChartHolomorphicForm (U : Opens E) (q : ℕ) (a : E → Form E q)
    (ha : AnalyticOnNhd ℂ a U) : Holomorphic.DeRhamComplex.forms E U q := by
  let A := analyticChartSmoothForm U q a ha
  let α := OpenEquivalence.smoothOpenManifoldEquiv U q A
  have hPure : ManifoldBidegree.HasManifoldBidegree E U q 0 α.val :=
    (Open.ManifoldPurity.Holomorphic.smoothOpenManifoldEquiv_pure_iff (p := q) (q := 0) A).mpr
      (fun y => restrictedCovector_pure q (a y))
  let H : ManifoldBidegree.PureManifoldForm E U q 0 := ⟨α,hPure⟩
  refine ⟨H,Holomorphic.DeRhamComplex.dDoublePrime_zero_of_derivative_pure q H ?_⟩
  change ManifoldBidegree.HasManifoldBidegree E U (q+1) 0 (Algebra.SmoothManifoldForm.d α).val
  rw [OpenEquivalence.smoothOpenManifoldEquiv_d,analyticChartSmoothForm_d]
  apply (Open.ManifoldPurity.Holomorphic.smoothOpenManifoldEquiv_pure_iff
    (p := q+1) (q := 0) _).mpr
  exact fun y => restrictedCovector_pure (q+1) (extDeriv a y)

theorem analyticChartHolomorphicForm_inclusion (U : Opens E) (q : ℕ) (a : E → Form E q)
    (ha : AnalyticOnNhd ℂ a U) :
    Holomorphic.DeRhamComplex.inclusion E U q (analyticChartHolomorphicForm U q a ha) =
      OpenEquivalence.smoothOpenManifoldEquiv U q (analyticChartSmoothForm U q a ha) := rfl

#print axioms analyticChartSmoothForm_d
#print axioms analyticChartHolomorphicForm_inclusion

end
end MumfordUpstream.LogarithmicMeridian
