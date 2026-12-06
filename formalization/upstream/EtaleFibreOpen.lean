import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! A rational point in an étale fibre is the whole fibre of an open
neighborhood of that point in the total scheme. -/

namespace MumfordUpstream.EtaleFibreOpen

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set

noncomputable section

private theorem section_isOpenImmersion {X S : Scheme.{0}} (f : X ⟶ S) [Etale f]
    (e : S ⟶ X) (he : e ≫ f = 𝟙 S) : IsOpenImmersion e := by
  let W : MorphismProperty Scheme.{0} := @IsOpenImmersion
  let Q : MorphismProperty Scheme.{0} := @Etale
  let : W.IsStableUnderBaseChange := inferInstanceAs
    ((@IsOpenImmersion : MorphismProperty Scheme.{0}).IsStableUnderBaseChange)
  let : W.IsMultiplicative := inferInstanceAs
    ((@IsOpenImmersion : MorphismProperty Scheme.{0}).IsMultiplicative)
  let : Q.IsStableUnderBaseChange := inferInstanceAs
    (MorphismProperty.IsStableUnderBaseChange (@Etale : MorphismProperty Scheme.{0}))
  let : W.HasOfPostcompProperty Q :=
    (MorphismProperty.hasOfPostcompProperty_iff_le_diagonal (P := W) (Q := Q)).2
      (fun _ _ g hg => by
        let : Etale g := hg
        exact inferInstanceAs (IsOpenImmersion (pullback.diagonal g)))
  have hc : IsOpenImmersion (e ≫ f) := he ▸ inferInstanceAs (IsOpenImmersion (𝟙 S))
  exact MorphismProperty.of_postcomp W (W' := Q) e f (show Etale f from inferInstance) hc

/-- Remove the unchosen part of the fibre over a closed immersion. The
remaining fibre is the specified section, scheme-theoretically. -/
theorem exists_fibreOpen {E B S : Scheme.{0}} (f : E ⟶ B) [Etale f]
    (b : S ⟶ B) [IsClosedImmersion b] (e : S ⟶ E) (he : e ≫ f = b) :
    ∃ (U : E.Opens) (eU : S ⟶ U.toScheme), eU ≫ U.ι = e ∧
      IsPullback eU (𝟙 S) (U.ι ≫ f) b := by
  let p := pullback.fst f b
  let q := pullback.snd f b
  let t := pullback.lift e (𝟙 S) (he.trans (Category.id_comp b).symm)
  have ht₁ : t ≫ p = e := pullback.lift_fst _ _ _
  have ht₂ : t ≫ q = 𝟙 S := pullback.lift_snd _ _ _
  let : IsOpenImmersion t := section_isOpenImmersion q t ht₂
  let U : E.Opens := ⟨(p '' (range t)ᶜ)ᶜ,
    (p.isClosedEmbedding.isClosedMap _ t.isOpenEmbedding.isOpen_range.isClosed_compl).isOpen_compl⟩
  have hU : p ⁻¹ᵁ U = t.opensRange := by
    ext x
    change p x ∉ p '' (range t)ᶜ ↔ x ∈ range t
    constructor
    · intro hx
      by_contra ht
      exact hx ⟨x, ht, rfl⟩
    · rintro hx ⟨y, hy, hxy⟩
      exact hy ((p.isClosedEmbedding.injective hxy).symm ▸ hx)
  have heU : range e ⊆ range U.ι := by
    rw [U.range_ι]
    intro y hy
    obtain ⟨x, rfl⟩ := hy
    have hx := congrArg (fun k : S ⟶ E => k x) ht₁
    rw [Scheme.Hom.comp_apply] at hx
    have ht : t x ∈ p ⁻¹ᵁ U := by
      rw [hU]
      exact ⟨x, rfl⟩
    exact hx ▸ ht
  let eU := IsOpenImmersion.lift U.ι e heU
  have heUcomp : eU ≫ U.ι = e := IsOpenImmersion.lift_fac _ _ _
  have h₀ : IsPullback eU t U.ι p := by
    exact IsOpenImmersion.isPullback eU t U.ι p (ht₁.trans heUcomp.symm) (by rw [U.opensRange_ι]; exact hU)
  have h₁ : IsPullback q p b f := (IsPullback.of_hasPullback f b).flip
  have h₂ := (h₀.flip.paste_horiz h₁).flip
  exact ⟨U, eU, heUcomp, ht₂ ▸ h₂⟩

#print axioms exists_fibreOpen

end

end MumfordUpstream.EtaleFibreOpen

