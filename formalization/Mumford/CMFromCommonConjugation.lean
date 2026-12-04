import Mathlib.NumberTheory.NumberField.CMField

/-! # A common conjugation on a possibly non-Galois number field -/

namespace Mumford.CMFromCommonConjugation

open NumberField ComplexEmbedding InfinitePlace IntermediateField Algebra

noncomputable section

/-- A nontrivial rational automorphism which induces complex conjugation
at every embedding makes the number field CM. The field itself need not
be normal over `ℚ`. -/
theorem isCMField_of_common_conjugation (K : Type*) [Field K] [NumberField K]
    (σ : K ≃ₐ[ℚ] K) (hσ₀ : σ ≠ 1) (hσ : ∀ φ : K →+* ℂ, IsConj φ σ) : IsCMField K := by
  let φ : K →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  have hσ' : Nat.card (Subgroup.zpowers σ) = 2 := by
    rw [Nat.card_zpowers, orderOf_isConj_two_of_ne_one (hσ φ)]
    exact hσ₀
  let L := (fixedField (Subgroup.zpowers σ) : IntermediateField ℚ K)
  have : IsTotallyComplex K := ⟨fun w =>
    ⟨w.embedding, (isConj_ne_one_iff (hσ w.embedding)).mp hσ₀, mk_embedding w⟩⟩
  have : IsTotallyReal L := ⟨fun w => by
    obtain ⟨W, rfl⟩ := w.comap_surjective (K := K)
    dsimp only
    rw [← mk_embedding W, comap_mk, isReal_mk_iff]
    apply ComplexEmbedding.isReal_iff.mpr
    ext x
    change star (W.embedding (x : K)) = W.embedding (x : K)
    have hx := (mem_fixedField_iff _ _).mp x.property σ (Subgroup.mem_zpowers σ)
    rw [← (hσ W.embedding).eq, hx]⟩
  have : IsQuadraticExtension L K := ⟨by
    change Module.finrank (fixedField (Subgroup.zpowers σ) : IntermediateField ℚ K) K = 2
    rw [finrank_fixedField_eq_card, hσ']⟩
  exact IsCMField.ofCMExtension L K

#print axioms isCMField_of_common_conjugation

end

end Mumford.CMFromCommonConjugation
