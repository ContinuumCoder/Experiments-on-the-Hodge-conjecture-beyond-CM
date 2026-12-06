import OAI.AlgebraicGeometry.ComplexMultiplication.CM.ImaginaryElement

/-! The quadratic CM type with its stipulated holomorphic embedding. -/

namespace Mumford.QuadraticCompanion

open Module OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM EmbeddingHodgeType.CM

noncomputable section

variable {E : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]

private theorem conjugate_ne (σ : E →ₐ[ℚ] ℂ) : conjugateEmbedding σ ≠ σ := by
  intro h
  obtain ⟨x, hx⟩ := TypeHodgeStructure.CMEmbeddingType.exists_positive_im σ
  have he := congrArg (fun ρ : E →ₐ[ℚ] ℂ => (ρ x).im) h
  change -(σ x).im = (σ x).im at he
  linarith

open Classical in
/-- The CM type of a quadratic field with the stipulated holomorphic line. -/
def chosenType (hE : finrank ℚ E = 2) (σ : E →ₐ[ℚ] ℂ) : TypeHodgeStructure.CMEmbeddingType E := by
  refine ⟨fun τ => decide (τ = σ), fun τ => ?_⟩
  have hu : (Finset.univ : Finset (E →ₐ[ℚ] ℂ)) = {σ, conjugateEmbedding σ} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [AlgHom.card, hE, Ne.symm (conjugate_ne σ)]
  have hτ : τ = σ ∨ τ = conjugateEmbedding σ := by
    have hm : τ ∈ ({σ, conjugateEmbedding σ} : Finset (E →ₐ[ℚ] ℂ)) := hu ▸ Finset.mem_univ τ
    simpa using hm
  rcases hτ with rfl | rfl <;> simp [conjugate_ne]

theorem chosenType_holomorphic (hE : finrank ℚ E = 2) (σ : E →ₐ[ℚ] ℂ) :
    EmbeddingDecomposition.CM.embeddingVector E σ ∈ (chosenType hE σ).hodgeStructure.holomorphic := by
  apply ((chosenType hE σ).embeddingVector_mem_subspace true σ).mpr
  simp [chosenType]

#print axioms chosenType_holomorphic

end

end Mumford.QuadraticCompanion
