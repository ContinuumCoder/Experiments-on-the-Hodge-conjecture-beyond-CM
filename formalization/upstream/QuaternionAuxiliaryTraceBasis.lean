import Mumford.TraceNorm
import Mumford.SeparabilityTensor
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The three matched embedding labels give the trace comparison and
the actual extended cubic basis of the marked auxiliary sixfold. -/

namespace Mumford.QuaternionHodgeStructure

open Module

noncomputable section

variable {F K E : Type} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
  [Field K] [Algebra ℚ K] [Algebra K ℂ] [IsScalarTower ℚ K ℂ]
  [Field E] [Algebra ℚ E] [Algebra F E] [Algebra K E] [IsScalarTower ℚ K E]
  [IsScalarTower ℚ F E] [FiniteDimensional K E] [Algebra.IsSeparable K E]

variable (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ))
  (hLabels : ∀ (i : Fin 3) (x : F), τ i (algebraMap F E x) = labels i x)

include τ labels hLabels in
/-- The actual trace on an element of the cubic field is the base
change of its rational trace, from the matched embeddings. -/
theorem trace_cubic_element_over_quadratic (x : F) :
    Algebra.trace K E (algebraMap F E x) = algebraMap ℚ K (Algebra.trace ℚ F x) := by
  apply (algebraMap K ℂ).injective
  rw [← IsScalarTower.algebraMap_apply ℚ K ℂ,
    trace_eq_sum_embeddings ℂ, trace_eq_sum_embeddings ℂ]
  classical
  rw [← τ.sum_comp, ← labels.sum_comp]
  exact Finset.sum_congr rfl fun i _ => hLabels i x

include τ labels hLabels in
theorem cubicBasis_linearIndependent_over_quadratic (e : Basis (Fin 3) ℚ F) :
    LinearIndependent K (fun i => algebraMap F E (e i)) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw j
  let m : E →ₗ[K] K :=
    (Algebra.trace K E).comp (LinearMap.mulLeft K (algebraMap F E (e.traceDual j)))
  have hm := congrArg m hw
  rw [map_sum, map_zero] at hm
  have he (i : Fin 3) : m (algebraMap F E (e i)) = if i = j then 1 else 0 := by
    change Algebra.trace K E (algebraMap F E (e.traceDual j) * algebraMap F E (e i)) = _
    rw [← map_mul, trace_cubic_element_over_quadratic τ labels hLabels,
      mul_comm (e.traceDual j), e.trace_mul_traceDual]
    split <;> simp_all
  simp only [map_smul, he, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hm
  exact hm

include τ labels hLabels in
def extendedCubicBasis (e : Basis (Fin 3) ℚ F) (hE : finrank K E = 3) : Basis (Fin 3) K E :=
  basisOfLinearIndependentOfCardEqFinrank
    (cubicBasis_linearIndependent_over_quadratic τ labels hLabels e)
    (by rw [Fintype.card_fin,hE])

theorem extendedCubicBasis_apply (e : Basis (Fin 3) ℚ F) (hE : finrank K E = 3) (i : Fin 3) :
    extendedCubicBasis τ labels hLabels e hE i = algebraMap F E (e i) := by
  simp [extendedCubicBasis]

#print axioms trace_cubic_element_over_quadratic
#print axioms extendedCubicBasis_apply

end

end Mumford.QuaternionHodgeStructure
