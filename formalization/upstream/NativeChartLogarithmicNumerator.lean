import MumfordUpstream.AnalyticChartHolomorphicPullback
import MumfordUpstream.HolomorphicNormalChartCoefficients
import MumfordUpstream.NormalLogNumeratorRealization
import MumfordUpstream.NormalChartLogClosedComparison

/-! In a normal coordinate chart the kernel of ordinary holomorphic
restriction is exactly the ordinary numerator of a local logarithmic form. -/

namespace MumfordUpstream.LogarithmicMeridian

open Filter TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

private abbrev Form (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] (n : ℕ) := F [⋀^Fin n]→L[ℂ] ℂ

theorem analyticChartHolomorphicForm_eq_zero_iff (U : Opens E) (q : ℕ)
    (a : E → Form E q) (ha : AnalyticOnNhd ℂ a U) :
    analyticChartHolomorphicForm U q a ha = 0 ↔ ∀ x ∈ U, a x = 0 := by
  constructor
  · intro h x hx
    have h' := congrArg ((OpenEquivalence.smoothOpenManifoldEquiv U q).symm ∘
      Holomorphic.DeRhamComplex.inclusion E U q) h
    simp only [Function.comp_apply, (Holomorphic.DeRhamComplex.inclusion E U q).map_zero,
      (OpenEquivalence.smoothOpenManifoldEquiv U q).symm.map_zero,analyticChartHolomorphicForm_inclusion,
      LinearEquiv.symm_apply_apply] at h'
    have hR := congrArg (fun f : OpenD.SmoothOpenForm U q => f ⟨x,hx⟩) h'
    exact (ContinuousAlternatingMap.restrictScalarsLI (𝕜 := ℂ) (E := E) (F := ℂ) ℝ).injective hR
  · intro h
    have hz : analyticChartHolomorphicForm U q (fun _ => 0) (fun _ _ => analyticAt_const) = 0 := by
      apply Holomorphic.HolomorphicPullback.inclusion_injective q
      rw [analyticChartHolomorphicForm_inclusion,(Holomorphic.DeRhamComplex.inclusion E U q).map_zero,
        ← (OpenEquivalence.smoothOpenManifoldEquiv U q).map_zero]
      congr 1
    rw [← hz]
    exact analyticChartHolomorphicForm_congr _ _ _ _ (fun x hx => h x hx)

/-- The normal zero divisor as an open in the horizontal coordinate space. -/
def normalZeroOpen (V : Opens (E × ℂ)) : Opens E :=
  ⟨(fun x => (x, (0 : ℂ))) ⁻¹' V, V.isOpen.preimage (continuous_id.prodMk continuous_const)⟩

private abbrev i₀ := ContinuousLinearMap.inl ℂ E ℂ

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
private theorem normalZeroOpen_mapsTo (V : Opens (E × ℂ)) :
    Set.MapsTo (i₀ (E := E)) (normalZeroOpen V) V := fun _ h => h

/-- Ordinary restriction to the normal zero divisor on chart sections. -/
def nativeNormalZeroRestriction (V : Opens (E × ℂ)) (q : ℕ) :=
  Holomorphic.HolomorphicPullback.pullback
    (coordinateOpenMap (i₀ (E := E)) (normalZeroOpen V) V (normalZeroOpen_mapsTo V))
    (coordinateOpenMap_contMDiff _ _ _ _) q

theorem nativeNormalZeroRestriction_eq_zero_iff (V : Opens (E × ℂ)) (q : ℕ)
    (W : E × ℂ → Form (E × ℂ) q) (hW : AnalyticOnNhd ℂ W V) :
    nativeNormalZeroRestriction V q (analyticChartHolomorphicForm V q W hW) = 0 ↔
      ∀ x ∈ normalZeroOpen V, ambientTangentialCoefficient (W (x,0)) = 0 := by
  rw [nativeNormalZeroRestriction,analyticChartHolomorphicForm_pullback_linear]
  exact analyticChartHolomorphicForm_eq_zero_iff _ _ _ _

/-- Multiplication of a logarithmic expression by the normal coordinate,
with its holomorphic extension defined on the full chart. -/
def normalAnalyticNumerator {n : ℕ} (a : E × ℂ → Form E (n+1)) (b : E × ℂ → Form E n)
    (z : E × ℂ) : Form (E × ℂ) (n+1) :=
  z.2 • ambientHorizontalExtension (a z) + ambientVerticalExtension (b z)

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem normalAnalyticNumerator_analyticAt {n : ℕ} {a : E × ℂ → Form E (n+1)} {b : E × ℂ → Form E n}
    {z : E × ℂ} (ha : AnalyticAt ℂ a z) (hb : AnalyticAt ℂ b z) :
    AnalyticAt ℂ (normalAnalyticNumerator a b) z :=
  (analyticAt_snd.smul (ambientHorizontalExtension_analyticAt ha)).add (ambientVerticalExtension_analyticAt hb)

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem normalAnalyticNumerator_tangential_zero {n : ℕ} (a : E × ℂ → Form E (n+1))
    (b : E × ℂ → Form E n) (x : E) :
    ambientTangentialCoefficient (normalAnalyticNumerator a b (x,0)) = 0 := by
  change ambientTangentialCoefficient ((0 : ℂ) • ambientHorizontalExtension (a (x,0)) +
    ambientVerticalExtension (b (x,0))) = 0
  have h₀ : (0 : ℂ) • ambientHorizontalExtension (a (x,0)) = (0 : Form (E × ℂ) (n+1)) := by
    ext v
    exact zero_mul _
  rw [h₀,zero_add,ambientTangentialCoefficient_verticalExtension]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem normalAnalyticNumerator_fraction {n : ℕ} (a : E × ℂ → Form E (n+1)) (b : E × ℂ → Form E n)
    {z : E × ℂ} (hz : z.2 ≠ 0) :
    z.2⁻¹ • normalAnalyticNumerator a b z = logarithmicFormOfCoefficients a b z := by
  rw [normalAnalyticNumerator,smul_add,smul_smul,inv_mul_cancel₀ hz,one_smul,logarithmicFormOfCoefficients]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]

/-- A native holomorphic numerator in the ordinary restriction kernel
has a logarithmic fraction at every point of the chart divisor. -/
theorem nativeNormalChart_logarithmicFraction (V : Opens (E × ℂ)) (n : ℕ)
    (w : Holomorphic.DeRhamComplex.forms (E × ℂ) V (n+1))
    (hw : nativeNormalZeroRestriction V (n+1) w = 0) (x : normalZeroOpen V) :
    ∃ W : E × ℂ → Form (E × ℂ) (n+1), ∃ hW : AnalyticOnNhd ℂ W V,
    ∃ a : E × ℂ → Form E (n+1),
      analyticChartHolomorphicForm V (n+1) W hW = w ∧ AnalyticAt ℂ a (x,0) ∧
      AnalyticAt ℂ (fun z => ambientNormalCoefficient (W z)) (x,0) ∧
      ∀ᶠ z : E × ℂ in 𝓝 ((x : E),(0 : ℂ)), z.2 ≠ 0 →
        z.2⁻¹ • W z = logarithmicFormOfCoefficients a (fun u => ambientNormalCoefficient (W u)) z := by
  obtain ⟨W,hW,h⟩ := exists_analyticChartHolomorphicCoefficients V (n+1) w
  rw [← h] at hw
  have hv := (nativeNormalZeroRestriction_eq_zero_iff V (n+1) W hW).mp hw
  have hNear : ∀ᶠ y in 𝓝 (x : E), ambientTangentialCoefficient (W (y,0)) = 0 :=
    (normalZeroOpen V).isOpen.eventually_mem x.property |>.mono fun y hy => hv y hy
  obtain ⟨a,ha,hb,hEq⟩ := exists_logarithmicCoefficients_of_numerator n (x : E) W (fun _ => 1)
    (hW _ x.property) analyticAt_const one_ne_zero hNear
  exact ⟨W,hW,a,h,ha,by simpa only [inv_one,one_smul] using hb,
    by simpa only [mul_one,inv_one,one_smul] using hEq⟩

#print axioms nativeNormalZeroRestriction_eq_zero_iff
#print axioms normalAnalyticNumerator_fraction
#print axioms nativeNormalChart_logarithmicFraction

end
end MumfordUpstream.LogarithmicMeridian
