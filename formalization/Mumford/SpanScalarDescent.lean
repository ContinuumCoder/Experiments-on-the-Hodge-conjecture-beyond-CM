import Mumford.IntertwinerDescent
import Mathlib.RingTheory.Trace.Basic

/-! # Descending the rational span of specified cohomology classes -/

namespace Mumford.IntertwinerDescent

open Module
open scoped TensorProduct

noncomputable section

variable {K V : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [AddCommGroup V] [Module ℚ V]

/-- A rational vector in the scalar-extended span of rational vectors is
already in their rational span. -/
theorem mem_rationalSpan_of_tmul_mem_span (s : Set V) (v : V)
    (hv : (1 : K) ⊗ₜ[ℚ] v ∈ Submodule.span K ((fun a : V => (1 : K) ⊗ₜ[ℚ] a) '' s)) :
    v ∈ Submodule.span ℚ s := by
  let D := Submodule.span ℚ s
  let f := D.subtype.baseChange K
  have hspan : Submodule.span K ((fun a : V => (1 : K) ⊗ₜ[ℚ] a) '' s) ≤ f.range := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨(1 : K) ⊗ₜ[ℚ] (⟨a, Submodule.subset_span ha⟩ : D), ?_⟩
    exact LinearMap.baseChange_tmul _ _ _
  obtain ⟨x, hx⟩ := hspan hv
  let c : K →ₗ[ℚ] ℚ := (Module.finrank ℚ K : ℚ)⁻¹ • Algebra.trace ℚ K
  have htrace : Algebra.trace ℚ K (1 : K) = (Module.finrank ℚ K : ℚ) := by
    simpa [nsmul_eq_mul] using Algebra.trace_algebraMap (R := ℚ) (S := K) (1 : ℚ)
  have hdeg : (Module.finrank ℚ K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hc : c 1 = 1 := by
    change (Module.finrank ℚ K : ℚ)⁻¹ * Algebra.trace ℚ K (1 : K) = 1
    rw [htrace, inv_mul_cancel₀ hdeg]
  have h := congrArg (coefficientProjection c) hx
  change coefficientProjection c (D.subtype.baseChange K x) = coefficientProjection c ((1 : K) ⊗ₜ[ℚ] v) at h
  rw [coefficientProjection_baseChange, coefficientProjection_tmul, hc, one_smul] at h
  exact h ▸ (coefficientProjection c x).property

#print axioms mem_rationalSpan_of_tmul_mem_span

end

end Mumford.IntertwinerDescent
