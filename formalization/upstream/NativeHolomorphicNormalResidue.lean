import MumfordUpstream.AnalyticChartResidueSubcomplex
import MumfordUpstream.HolomorphicNormalChartCoefficients

/-! A native holomorphic numerator on the actual chart determines its
normal contraction on the divisor independently of representatives. -/

namespace MumfordUpstream.LogarithmicMeridian

open TopologicalSpace ContinuousAlternatingMap
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

private abbrev Form (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] (n : ℕ) := F [⋀^Fin n]→L[ℂ] ℂ

theorem analyticChartHolomorphicForm_coefficients_unique (V : Opens E) (q : ℕ)
    (a b : E → Form E q) (ha : AnalyticOnNhd ℂ a V) (hb : AnalyticOnNhd ℂ b V)
    (h : analyticChartHolomorphicForm V q a ha = analyticChartHolomorphicForm V q b hb) :
    ∀ x ∈ V, a x = b x := by
  have h' := congrArg ((OpenEquivalence.smoothOpenManifoldEquiv V q).symm ∘
    Holomorphic.DeRhamComplex.inclusion E V q) h
  simp only [Function.comp_apply,analyticChartHolomorphicForm_inclusion,LinearEquiv.symm_apply_apply] at h'
  intro x hx
  have hR := congrArg (fun f : OpenD.SmoothOpenForm V q => f ⟨x,hx⟩) h'
  exact (ContinuousAlternatingMap.restrictScalarsLI (𝕜 := ℂ) (E := E) (F := ℂ) ℝ).injective hR

variable [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]

def nativeHolomorphicNormalResidue (V : Opens (E × ℂ)) (n : ℕ)
    (a : Holomorphic.DeRhamComplex.forms (E × ℂ) V (n+1)) :
    Holomorphic.DeRhamComplex.forms E (normalZeroOpen V) n :=
  let w := (exists_analyticChartHolomorphicCoefficients V (n+1) a).choose
  let hw := (exists_analyticChartHolomorphicCoefficients V (n+1) a).choose_spec.choose
  analyticHolomorphicNormalResidue V n w hw

theorem nativeHolomorphicNormalResidue_of_coefficients (V : Opens (E × ℂ)) (n : ℕ)
    (W : E × ℂ → Form (E × ℂ) (n+1)) (hW : AnalyticOnNhd ℂ W V) :
    nativeHolomorphicNormalResidue V n (analyticChartHolomorphicForm V (n+1) W hW) =
      analyticHolomorphicNormalResidue V n W hW := by
  let a := analyticChartHolomorphicForm V (n+1) W hW
  let h := exists_analyticChartHolomorphicCoefficients V (n+1) a
  let w := h.choose
  let hw := h.choose_spec.choose
  have ha : analyticChartHolomorphicForm V (n+1) w hw = a := h.choose_spec.choose_spec
  change analyticHolomorphicNormalResidue V n w hw = analyticHolomorphicNormalResidue V n W hW
  apply analyticChartHolomorphicForm_congr
  intro x hx
  exact congrArg ambientNormalCoefficient (analyticChartHolomorphicForm_coefficients_unique V (n+1) w W hw hW ha (x,0) hx)

/-- For any native numerator with zero tangential restriction, the
differentiated fraction has a numerator whose native residue is minus
the exterior derivative of the original native residue. -/
theorem nativeHolomorphicNormalResidue_logarithmicDifferential (V : Opens (E × ℂ)) (n : ℕ)
    (a : Holomorphic.DeRhamComplex.forms (E × ℂ) V (n+1))
    (ha : nativeNormalZeroRestriction V (n+1) a = 0) :
    ∃ (W : E × ℂ → Form (E × ℂ) (n+1)) (hW : AnalyticOnNhd ℂ W V)
      (W' : E × ℂ → Form (E × ℂ) (n+2)) (hW' : AnalyticOnNhd ℂ W' V),
      analyticChartHolomorphicForm V (n+1) W hW = a ∧
      nativeNormalZeroRestriction V (n+2) (analyticChartHolomorphicForm V (n+2) W' hW') = 0 ∧
      Holomorphic.DeRhamComplex.differential (E × ℂ) (normalChartPuncturedOpen V) (n+1)
        (holomorphicChartFraction V (n+1) W hW) = holomorphicChartFraction V (n+2) W' hW' ∧
      nativeHolomorphicNormalResidue V (n+1) (analyticChartHolomorphicForm V (n+2) W' hW') =
        -Holomorphic.DeRhamComplex.differential E (normalZeroOpen V) n (nativeHolomorphicNormalResidue V n a) := by
  obtain ⟨W,hW,h⟩ := exists_analyticChartHolomorphicCoefficients V (n+1) a
  obtain ⟨W',hW',hK,hD,hR⟩ := nativeChartLogFraction_signed_residue V n W hW
    ((congrArg (nativeNormalZeroRestriction V (n+1)) h).trans ha)
  refine ⟨W,hW,W',hW',h,hK,hD,?_⟩
  rw [← h,nativeHolomorphicNormalResidue_of_coefficients,nativeHolomorphicNormalResidue_of_coefficients]
  exact hR

#print axioms nativeHolomorphicNormalResidue_logarithmicDifferential

end
end MumfordUpstream.LogarithmicMeridian
