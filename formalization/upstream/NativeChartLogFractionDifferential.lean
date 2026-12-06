import MumfordUpstream.AnalyticNormalDivisionOnChart
import MumfordUpstream.NativeChartLogarithmicDifferential

/-! The differential of a logarithmic fraction on the punctured chart
has an ordinary holomorphic numerator on the full chart. -/

namespace MumfordUpstream.LogarithmicMeridian

open TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]

private abbrev Form (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] (n : ℕ) := F [⋀^Fin n]→L[ℂ] ℂ

def holomorphicChartFraction (V : Opens (E × ℂ)) (q : ℕ) (w : E × ℂ → Form (E × ℂ) q)
    (hw : AnalyticOnNhd ℂ w V) : Holomorphic.DeRhamComplex.forms (E × ℂ) (normalChartPuncturedOpen V) q :=
  analyticChartHolomorphicForm (normalChartPuncturedOpen V) q
    (fun z => z.2⁻¹ • w z) (fun z hz => (analyticAt_snd.inv hz.2).smul (hw z hz.1))

private theorem degreeZero_ambientTangentialCoefficient_injective :
    Function.Injective (ambientTangentialCoefficient (E := E) (n := 0)) := by
  intro a b h
  ext v
  have he : (⇑(ContinuousLinearMap.inl ℂ E ℂ)) ∘ (Fin.elim0 : Fin 0 → E) = v :=
    funext (fun i => i.elim0)
  exact he ▸ DFunLike.congr_fun h (Fin.elim0 : Fin 0 → E)

private theorem degreeZero_chartLogFractionDifferential (V : Opens (E × ℂ))
    (W : E × ℂ → Form (E × ℂ) 0) (hW : AnalyticOnNhd ℂ W V)
    (hK : nativeNormalZeroRestriction V 0 (analyticChartHolomorphicForm V 0 W hW) = 0) :
    ∃ N : E × ℂ → Form (E × ℂ) 1, ∃ hN : AnalyticOnNhd ℂ N V,
      nativeNormalZeroRestriction V 1 (analyticChartHolomorphicForm V 1 N hN) = 0 ∧
      Holomorphic.DeRhamComplex.differential (E × ℂ) (normalChartPuncturedOpen V) 0
        (holomorphicChartFraction V 0 W hW) = holomorphicChartFraction V 1 N hN := by
  let Q := chartNormalQuotient W
  have hZero := (nativeNormalZeroRestriction_eq_zero_iff V 0 W hW).mp hK
  obtain ⟨hQ,hEQ⟩ := analyticOnNhd_chartNormalQuotient V W hW
    (fun x hx => degreeZero_ambientTangentialCoefficient_injective
      (show ambientTangentialCoefficient (W (x,0)) = ambientTangentialCoefficient 0 from hZero x hx))
  let N (z : E × ℂ) := z.2 • extDeriv Q z
  have hN : AnalyticOnNhd ℂ N V := fun z hz => analyticAt_snd.smul (analyticAt_extDeriv (hQ z hz))
  refine ⟨N,hN,(nativeNormalZeroRestriction_eq_zero_iff V 1 N hN).mpr (fun y _ => ?_),?_⟩
  · change ambientTangentialCoefficient ((0 : ℂ) • extDeriv Q (y,0)) = 0
    rw [zero_smul]
    rfl
  · have hF : holomorphicChartFraction V 0 W hW =
        analyticChartHolomorphicForm (normalChartPuncturedOpen V) 0 Q (fun z hz => hQ z hz.1) := by
      apply analyticChartHolomorphicForm_congr
      intro z hz
      change z.2⁻¹ • W z = Q z
      rw [hEQ z hz.1,smul_smul,inv_mul_cancel₀ hz.2,one_smul]
    rw [hF,analyticChartHolomorphicForm_d]
    apply analyticChartHolomorphicForm_congr
    intro z hz
    change extDeriv Q z = z.2⁻¹ • (z.2 • extDeriv Q z)
    rw [smul_smul,inv_mul_cancel₀ hz.2,one_smul]

/-- On the genuine punctured open, the derivative of a native form
presented by a logarithmic numerator again has such a presentation. -/
theorem nativeChartLogFractionDifferential (V : Opens (E × ℂ)) (q : ℕ)
    (W : E × ℂ → Form (E × ℂ) q) (hW : AnalyticOnNhd ℂ W V)
    (hK : nativeNormalZeroRestriction V q (analyticChartHolomorphicForm V q W hW) = 0) :
    ∃ N : E × ℂ → Form (E × ℂ) (q+1), ∃ hN : AnalyticOnNhd ℂ N V,
      nativeNormalZeroRestriction V (q+1) (analyticChartHolomorphicForm V (q+1) N hN) = 0 ∧
      Holomorphic.DeRhamComplex.differential (E × ℂ) (normalChartPuncturedOpen V) q
        (holomorphicChartFraction V q W hW) = holomorphicChartFraction V (q+1) N hN := by
  cases q with
  | zero => exact degreeZero_chartLogFractionDifferential V W hW hK
  | succ n =>
    let A (z : E × ℂ) := ambientTangentialCoefficient (W z)
    let b (z : E × ℂ) := ambientNormalCoefficient (W z)
    let a := chartNormalQuotient A
    have hZero := (nativeNormalZeroRestriction_eq_zero_iff V (n+1) W hW).mp hK
    have hA : AnalyticOnNhd ℂ A V := fun z hz => ambientTangentialCoefficient_analyticAt (hW z hz)
    have hb : AnalyticOnNhd ℂ b V := fun z hz => ambientNormalCoefficient_analyticAt (hW z hz)
    obtain ⟨ha,hEQ⟩ := analyticOnNhd_chartNormalQuotient V A hA hZero
    have hF : holomorphicChartFraction V (n+1) W hW =
        analyticChartHolomorphicForm (normalChartPuncturedOpen V) (n+1) (logarithmicFormOfCoefficients a b)
          (fun z hz => logarithmicFormOfCoefficients_analyticAt hz.2 (ha z hz.1) (hb z hz.1)) := by
      apply analyticChartHolomorphicForm_congr
      intro z hz
      change z.2⁻¹ • W z = logarithmicFormOfCoefficients a b z
      apply puncturedNormalCoefficient_ext hz.2
      · rw [logarithmicFormOfCoefficients_tangential]
        change z.2⁻¹ • A z = a z
        rw [hEQ z hz.1,smul_smul,inv_mul_cancel₀ hz.2,one_smul]
      · rw [logarithmicFormOfCoefficients_normal]
        ext v
        rfl
    let N := normalAnalyticNumerator (tangentialExtDeriv a) (logarithmicNormalDifferential a b)
    have hN : AnalyticOnNhd ℂ N V := fun z hz => normalAnalyticNumerator_analyticAt
      (tangentialExtDeriv_analyticAt (ha z hz)) (logarithmicNormalDifferential_analyticAt (ha z hz) (hb z hz))
    refine ⟨N,hN,?_⟩
    rw [hF]
    exact analyticChartLogarithmicDifferential_eq_numerator_fraction V n a b ha hb

#print axioms nativeChartLogFractionDifferential

end
end MumfordUpstream.LogarithmicMeridian
