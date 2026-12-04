import Mumford.ComplexFixedField
import Mumford.Contractions

/-! # Transitivity of coefficient automorphisms on algebraic embeddings -/

namespace Mumford.ComplexEmbeddingTransitivity

open Mumford.ComplexFixedField Mumford.Contractions

noncomputable section

variable {F : Type*} [Field F] [Algebra ℚ F]

private abbrev E := algebraicClosure ℚ ℂ

private def algebraicLift [Algebra.IsAlgebraic ℚ F] (e : F →ₐ[ℚ] ℂ) : F →ₐ[ℚ] E :=
  e.codRestrict (algebraicClosure ℚ ℂ).toSubalgebra
    (fun x => mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic x).algHom e))

/-- Any two complex embeddings of a rational algebraic field are related
by an abstract rational automorphism of `ℂ`. The proof extends their
relative range isomorphism to the relative algebraic closure and then to `ℂ`. -/
theorem exists_automorphism_between_embeddings [Algebra.IsAlgebraic ℚ F]
    (e₁ e₂ : F →ₐ[ℚ] ℂ) : ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ.toAlgHom.comp e₁ = e₂ := by
  let f := algebraicLift e₁
  let g := algebraicLift e₂
  let A := f.range
  let B := g.range
  let t₁ : F ≃ₐ[ℚ] A := AlgEquiv.ofInjectiveField f
  let t₂ : F ≃ₐ[ℚ] B := AlgEquiv.ofInjectiveField g
  let h := t₁.symm.trans t₂
  let : IsAlgClosure A E := ⟨IsAlgClosure.isAlgClosed ℚ, Algebra.IsAlgebraic.extendScalars
    (R := ℚ) (algebraMap ℚ A).injective⟩
  let : IsAlgClosure B E := ⟨IsAlgClosure.isAlgClosed ℚ, Algebra.IsAlgebraic.extendScalars
    (R := ℚ) (algebraMap ℚ B).injective⟩
  let s := IsAlgClosure.equivOfEquiv E E h.toRingEquiv
  let s₀ : E ≃ₐ[ℚ] E :=
    { __ := s
      commutes' := fun q => by
        change s ((algebraMap A E) (algebraMap ℚ A q)) = (algebraMap B E) (algebraMap ℚ B q)
        rw [IsAlgClosure.equivOfEquiv_algebraMap]
        exact congrArg (algebraMap B E) (h.commutes q) }
  obtain ⟨σ, hσ⟩ := extends_algebraicClosure s₀
  refine ⟨σ, ?_⟩
  ext x
  change σ (e₁ x) = e₂ x
  change σ ((f x : E) : ℂ) = ((g x : E) : ℂ)
  rw [hσ]
  apply congrArg Subtype.val
  change s ((algebraMap A E) (t₁ x)) = (algebraMap B E) (t₂ x)
  rw [IsAlgClosure.equivOfEquiv_algebraMap]
  change (algebraMap B E) (t₂ (t₁.symm (t₁ x))) = _
  rw [t₁.symm_apply_apply]

/-- The coefficient action on an indexing of the three cubic embeddings
is transitive. -/
theorem embeddingPermutation_transitive [Algebra.IsAlgebraic ℚ F]
    (e : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (i j : Fin 3) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, embeddingPermutation e σ i = j := by
  obtain ⟨σ, hσ⟩ := exists_automorphism_between_embeddings (e i) (e j)
  exact ⟨σ, e.injective (by simpa [embeddingPermutation] using hσ)⟩

/-- A real embedding is fixed by ordinary complex conjugation. -/
theorem embeddingPermutation_conjugation_of_real (e : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (i : Fin 3)
    (hi : ∀ x, (e i x).im = 0) :
    embeddingPermutation e (Complex.conjAe.restrictScalars ℚ) i = i := by
  apply e.injective
  have h : (Complex.conjAe.restrictScalars ℚ).toAlgHom.comp (e i) = e i := by
    ext x
    change star (e i x) = e i x
    apply Complex.ext <;> simp [hi]
  simpa [embeddingPermutation] using h

#print axioms exists_automorphism_between_embeddings
#print axioms embeddingPermutation_transitive
#print axioms embeddingPermutation_conjugation_of_real

end

end Mumford.ComplexEmbeddingTransitivity
