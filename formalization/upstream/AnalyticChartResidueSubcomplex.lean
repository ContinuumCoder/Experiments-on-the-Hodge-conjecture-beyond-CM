import MumfordUpstream.AnalyticHolomorphicChartResidue

/-! Differentiation preserves the native logarithmic fractions and
induces the shifted exterior differential on their actual residues. -/

namespace MumfordUpstream.LogarithmicMeridian

open TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]

private abbrev Form (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] (n : ℕ) := F [⋀^Fin n]→L[ℂ] ℂ

private theorem tangentialCoefficient_normalNumerator (n : ℕ)
    (a : E × ℂ → Form E (n+1)) (b : E × ℂ → Form E n) (z : E × ℂ) :
    ambientTangentialCoefficient (normalAnalyticNumerator a b z) = z.2 • a z := by
  have h₁ (c d : Form (E × ℂ) (n+1)) :
      ambientTangentialCoefficient (c+d) = ambientTangentialCoefficient c + ambientTangentialCoefficient d := by
    ext v
    rfl
  have h₂ (t : ℂ) (c : Form (E × ℂ) (n+1)) :
      ambientTangentialCoefficient (t • c) = t • ambientTangentialCoefficient c := by
    ext v
    rfl
  rw [normalAnalyticNumerator,h₁,h₂,ambientTangentialCoefficient_horizontalExtension,
    ambientTangentialCoefficient_verticalExtension]
  ext v
  exact add_zero _

private theorem normalNumerator_eq_of_coefficients (n : ℕ)
    (W : E × ℂ → Form (E × ℂ) (n+1)) (a : E × ℂ → Form E (n+1)) (b : E × ℂ → Form E n)
    (z : E × ℂ) (hA : ambientTangentialCoefficient (W z) = z.2 • a z)
    (hB : ambientNormalCoefficient (W z) = b z) : normalAnalyticNumerator a b z = W z := by
  apply sub_eq_zero.mp
  apply ambientForm_eq_zero_of_coefficients
  · have h (c d : Form (E × ℂ) (n+1)) :
        ambientTangentialCoefficient (c-d) = ambientTangentialCoefficient c - ambientTangentialCoefficient d := by
      ext v
      rfl
    rw [h,tangentialCoefficient_normalNumerator,hA]
    exact sub_self _
  · have h (c d : Form (E × ℂ) (n+1)) :
        ambientNormalCoefficient (c-d) = ambientNormalCoefficient c - ambientNormalCoefficient d := by
      ext v
      rfl
    rw [h,normalAnalyticNumerator_normal,hB]
    exact sub_self _

theorem nativeChartLogNumerator_decomposition (V : Opens (E × ℂ)) (n : ℕ)
    (W : E × ℂ → Form (E × ℂ) (n+1)) (hW : AnalyticOnNhd ℂ W V)
    (hK : nativeNormalZeroRestriction V (n+1) (analyticChartHolomorphicForm V (n+1) W hW) = 0) :
    ∃ a : E × ℂ → Form E (n+1), ∃ b : E × ℂ → Form E n,
      AnalyticOnNhd ℂ a V ∧ AnalyticOnNhd ℂ b V ∧
      (∀ z ∈ V, normalAnalyticNumerator a b z = W z) := by
  let A (z : E × ℂ) := ambientTangentialCoefficient (W z)
  let a := chartNormalQuotient A
  let b (z : E × ℂ) := ambientNormalCoefficient (W z)
  have hA : AnalyticOnNhd ℂ A V := fun z hz => ambientTangentialCoefficient_analyticAt (hW z hz)
  have hb : AnalyticOnNhd ℂ b V := fun z hz => ambientNormalCoefficient_analyticAt (hW z hz)
  have hZero := (nativeNormalZeroRestriction_eq_zero_iff V (n+1) W hW).mp hK
  obtain ⟨ha,hAeq⟩ := analyticOnNhd_chartNormalQuotient V A hA hZero
  exact ⟨a,b,ha,hb,fun z hz => normalNumerator_eq_of_coefficients n W a b z (hAeq z hz) rfl⟩

theorem nativeChartLogFraction_signed_residue (V : Opens (E × ℂ)) (n : ℕ)
    (W : E × ℂ → Form (E × ℂ) (n+1)) (hW : AnalyticOnNhd ℂ W V)
    (hK : nativeNormalZeroRestriction V (n+1) (analyticChartHolomorphicForm V (n+1) W hW) = 0) :
    ∃ N : E × ℂ → Form (E × ℂ) (n+2), ∃ hN : AnalyticOnNhd ℂ N V,
      nativeNormalZeroRestriction V (n+2) (analyticChartHolomorphicForm V (n+2) N hN) = 0 ∧
      Holomorphic.DeRhamComplex.differential (E × ℂ) (normalChartPuncturedOpen V) (n+1)
        (holomorphicChartFraction V (n+1) W hW) = holomorphicChartFraction V (n+2) N hN ∧
      analyticHolomorphicNormalResidue V (n+1) N hN =
        -Holomorphic.DeRhamComplex.differential E (normalZeroOpen V) n
          (analyticHolomorphicNormalResidue V n W hW) := by
  obtain ⟨a,b,ha,hb,hEq⟩ := nativeChartLogNumerator_decomposition V n W hW hK
  let W₀ := normalAnalyticNumerator a b
  have hW₀ : AnalyticOnNhd ℂ W₀ V := fun z hz => normalAnalyticNumerator_analyticAt (ha z hz) (hb z hz)
  have hF : holomorphicChartFraction V (n+1) W hW =
      analyticChartHolomorphicForm (normalChartPuncturedOpen V) (n+1) (logarithmicFormOfCoefficients a b)
        (fun z hz => logarithmicFormOfCoefficients_analyticAt hz.2 (ha z hz.1) (hb z hz.1)) := by
    apply analyticChartHolomorphicForm_congr
    intro z hz
    change z.2⁻¹ • W z = logarithmicFormOfCoefficients a b z
    exact (congrArg (z.2⁻¹ • ·) (hEq z hz.1).symm).trans (normalAnalyticNumerator_fraction a b hz.2)
  let N := normalAnalyticNumerator (tangentialExtDeriv a) (logarithmicNormalDifferential a b)
  have hN : AnalyticOnNhd ℂ N V := fun z hz => normalAnalyticNumerator_analyticAt
    (tangentialExtDeriv_analyticAt (ha z hz)) (logarithmicNormalDifferential_analyticAt (ha z hz) (hb z hz))
  have hQ : analyticHolomorphicNormalResidue V n W₀ hW₀ = analyticHolomorphicNormalResidue V n W hW := by
    apply analyticChartHolomorphicForm_congr
    intro x hx
    exact congrArg ambientNormalCoefficient (hEq (x,0) hx)
  have hN₀ := analyticChartLogarithmicDifferential_eq_numerator_fraction V n a b ha hb
  refine ⟨N,hN,hN₀.1,?_,?_⟩
  · rw [hF]
    exact hN₀.2
  · rw [← hQ]
    exact analyticHolomorphicNormalResidue_differential V n a b ha hb

#print axioms nativeChartLogFraction_signed_residue

end
end MumfordUpstream.LogarithmicMeridian
