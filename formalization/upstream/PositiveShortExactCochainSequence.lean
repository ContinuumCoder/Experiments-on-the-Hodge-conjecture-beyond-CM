import MumfordUpstream.PositiveCochainDerivedDirectImage

/-! Extension by zero to integer degrees preserves short exact sequences
of nonnegative cochain complexes. -/

namespace MumfordUpstream.PositiveCochainDerivedDirectImage

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

variable {C : Type*} [Category C] [Abelian C]

private abbrev E := ComplexShape.embeddingUpIntGE 0

def positiveShortExactSequence (S : ShortComplex (CochainComplex C ℕ)) :
    ShortComplex (CochainComplex.Plus C) := by
  let F := E.extendFunctor C
  refine ShortComplex.mk (positiveComplexMap S.f) (positiveComplexMap S.g) ?_
  apply (CochainComplex.Plus.ι C).map_injective
  change F.map S.f ≫ F.map S.g = 0
  rw [← F.map_comp,S.zero,F.map_zero]

theorem positiveShortExactSequence_shortExact (S : ShortComplex (CochainComplex C ℕ)) (hs : S.ShortExact) :
    ((positiveShortExactSequence S).map (CochainComplex.Plus.ι C)).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact] at hs ⊢
  intro k
  by_cases hk : 0 ≤ k
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, k = (n : ℤ) := ⟨k.toNat,by omega⟩
    have hn : E.f n = (n : ℤ) := by simp [E,ComplexShape.embeddingUpIntGE]
    let e₁ := S.X₁.extendXIso E hn
    let e₂ := S.X₂.extendXIso E hn
    let e₃ := S.X₃.extendXIso E hn
    have hf : (extendMap S.f E).f (n : ℤ) ≫ e₂.hom = e₁.hom ≫ S.f.f n := by
      rw [extendMap_f S.f E hn]
      change (e₁.hom ≫ S.f.f n ≫ e₂.inv) ≫ e₂.hom = e₁.hom ≫ S.f.f n
      simp only [Category.assoc, e₂.inv_hom_id, Category.comp_id]
    have hg : (extendMap S.g E).f (n : ℤ) ≫ e₃.hom = e₂.hom ≫ S.g.f n := by
      rw [extendMap_f S.g E hn]
      change (e₂.hom ≫ S.g.f n ≫ e₃.inv) ≫ e₃.hom = e₂.hom ≫ S.g.f n
      simp only [Category.assoc, e₃.inv_hom_id, Category.comp_id]
    exact ShortComplex.shortExact_of_iso (ShortComplex.isoMk e₁ e₂ e₃ hf.symm hg.symm).symm (hs n)
  · have hz (K : CochainComplex C ℕ) : IsZero ((K.extend E).X k) := by
      apply K.isZero_extend_X E
      intro n
      have hn : E.f n = (n : ℤ) := by simp [E,ComplexShape.embeddingUpIntGE]
      rw [hn]
      omega
    have h₁ := hz S.X₁
    have h₂ := hz S.X₂
    have h₃ := hz S.X₃
    exact ShortComplex.Splitting.shortExact
      { r := 0
        s := 0
        f_r := h₁.eq_of_src _ _
        s_g := h₃.eq_of_src _ _
        id := h₂.eq_of_src _ _ }

#print axioms positiveShortExactSequence_shortExact

end
end MumfordUpstream.PositiveCochainDerivedDirectImage
