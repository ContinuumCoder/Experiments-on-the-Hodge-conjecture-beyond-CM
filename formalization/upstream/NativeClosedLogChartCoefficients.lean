import MumfordUpstream.AnalyticChartResidueSubcomplex
import MumfordUpstream.HolomorphicPuncturedChartRestriction

/-! The holomorphic closedness of the genuine punctured fraction
imposes both logarithmic differential equations on the full chart. -/

namespace MumfordUpstream.LogarithmicMeridian

open Filter TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped ContDiff Manifold Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]

private abbrev Form (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] (n : ℕ) := F [⋀^Fin n]→L[ℂ] ℂ

private theorem continuousOn_zero_of_normalPuncture {F : Type} [TopologicalSpace F] [T2Space F] [Zero F]
    (V : Opens (E × ℂ)) {f : E × ℂ → F} (h : ContinuousOn f V)
    (hz : ∀ z ∈ normalChartPuncturedOpen V, f z = 0) : ∀ z ∈ V, f z = 0 := by
  let I : normalChartPuncturedOpen V → V := Opens.inclusion (show normalChartPuncturedOpen V ≤ V from fun _ hz => hz.1)
  let K : Set V := {z | f z.val = 0}
  have hK : IsClosed K := isClosed_eq h.domRestrict continuous_const
  have hI : Set.range I ⊆ K := by rintro _ ⟨z,rfl⟩; exact hz z.val z.property
  intro z hz'
  exact closure_minimal hI hK (puncturedChartRestriction_dense V ⟨z,hz'⟩)

theorem nativeClosedLogChartCoefficients (V : Opens (E × ℂ)) (n : ℕ)
    (W : E × ℂ → Form (E × ℂ) (n+1)) (hW : AnalyticOnNhd ℂ W V)
    (hK : nativeNormalZeroRestriction V (n+1) (analyticChartHolomorphicForm V (n+1) W hW) = 0)
    (hD : Holomorphic.DeRhamComplex.differential (E × ℂ) (normalChartPuncturedOpen V) (n+1)
      (holomorphicChartFraction V (n+1) W hW) = 0) :
    ∃ a : E × ℂ → Form E (n+1), ∃ b : E × ℂ → Form E n,
      AnalyticOnNhd ℂ a V ∧ AnalyticOnNhd ℂ b V ∧
      (∀ z ∈ V, normalAnalyticNumerator a b z = W z) ∧
      ∀ z ∈ V, tangentialExtDeriv a z = 0 ∧ z.2 • fderiv ℂ a z (0,1) = tangentialExtDeriv b z := by
  obtain ⟨a,b,ha,hb,hW₀⟩ := nativeChartLogNumerator_decomposition V n W hW hK
  let L := logarithmicFormOfCoefficients a b
  let P := normalChartPuncturedOpen V
  have hL : AnalyticOnNhd ℂ L P := fun z hz =>
    logarithmicFormOfCoefficients_analyticAt hz.2 (ha z hz.1) (hb z hz.1)
  have he : holomorphicChartFraction V (n+1) W hW = analyticChartHolomorphicForm P (n+1) L hL := by
    apply analyticChartHolomorphicForm_congr
    intro z hz
    exact (congrArg (z.2⁻¹ • ·) (hW₀ z hz.1).symm).trans (normalAnalyticNumerator_fraction a b hz.2)
  rw [he,analyticChartHolomorphicForm_d] at hD
  have hz := (analyticChartHolomorphicForm_eq_zero_iff P (n+2) (extDeriv L)
    (fun z hz => analyticAt_extDeriv (hL z hz))).mp hD
  have h₁ : ∀ z ∈ P, tangentialExtDeriv a z = 0 := by
    intro z hz'
    have h := (logarithmicFormOfCoefficients_extDeriv hz'.2 (ha z hz'.1) (hb z hz'.1)).1
    rw [show logarithmicFormOfCoefficients a b = L from rfl,hz z hz'] at h
    exact h.symm
  have h₂ : ∀ z ∈ P, logarithmicNormalDifferential a b z = 0 := by
    intro z hz'
    have h := (logarithmicFormOfCoefficients_extDeriv hz'.2 (ha z hz'.1) (hb z hz'.1)).2
    rw [show logarithmicFormOfCoefficients a b = L from rfl,hz z hz'] at h
    have h0 : z.2 • ambientNormalCoefficient (0 : Form (E × ℂ) (n+2)) = 0 := by ext v; exact mul_zero _
    exact h.symm.trans h0
  refine ⟨a,b,ha,hb,hW₀,?_⟩
  intro z hz'
  have c₁ : ContinuousOn (tangentialExtDeriv a) V := fun z hz =>
    (tangentialExtDeriv_analyticAt (ha z hz)).continuousAt.continuousWithinAt
  have c₂ : ContinuousOn (logarithmicNormalDifferential a b) V := fun z hz =>
    (logarithmicNormalDifferential_analyticAt (ha z hz) (hb z hz)).continuousAt.continuousWithinAt
  exact ⟨continuousOn_zero_of_normalPuncture V c₁ h₁ z hz',
    sub_eq_zero.mp (continuousOn_zero_of_normalPuncture V c₂ h₂ z hz')⟩

#print axioms nativeClosedLogChartCoefficients

end
end MumfordUpstream.LogarithmicMeridian
