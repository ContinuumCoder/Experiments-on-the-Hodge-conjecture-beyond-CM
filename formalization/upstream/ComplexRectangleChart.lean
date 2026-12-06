import MumfordUpstream.ProperFlowNeighborhood

/-! Rectangles in a complex parameter open, with the real and imaginary
coordinates recorded as a product homeomorphism. -/

namespace Mumford.Cubic

open Set
open scoped Topology

noncomputable section

variable {S : Type*} [TopologicalSpace S]

/-- Use actual complex coordinates to identify an open parameter rectangle
with the product of its two coordinate intervals. -/
def complexRectangleHomeomorph (a b c d : ℝ) (e : S → ℂ)
    (he : Topology.IsEmbedding e)
    (hRange : {z : ℂ | z.re ∈ Ioo a b ∧ z.im ∈ Ioo c d} ⊆ range e) :
    {s : S // (e s).re ∈ Ioo a b ∧ (e s).im ∈ Ioo c d} ≃ₜ Ioo a b × Ioo c d := by
  classical
  let f (s : {s : S // (e s).re ∈ Ioo a b ∧ (e s).im ∈ Ioo c d}) :
      Ioo a b × Ioo c d := (⟨(e s.val).re,s.property.1⟩,⟨(e s.val).im,s.property.2⟩)
  have hg (z : Ioo a b × Ioo c d) : ∃ s, e s = ⟨z.1.val,z.2.val⟩ :=
    hRange (show (⟨z.1.val,z.2.val⟩ : ℂ) ∈ _ from ⟨z.1.property,z.2.property⟩)
  choose g hg using hg
  let g' (z : Ioo a b × Ioo c d) : {s : S // (e s).re ∈ Ioo a b ∧ (e s).im ∈ Ioo c d} :=
    ⟨g z,by rw [hg]; exact ⟨z.1.property,z.2.property⟩⟩
  refine ⟨⟨f,g',?_,?_⟩,?_,?_⟩
  · intro s
    apply Subtype.ext
    apply he.injective
    change e (g (f s)) = e s.val
    rw [hg]
  · intro z
    apply Prod.ext <;> apply Subtype.ext
    · change (e (g z)).re = z.1.val
      rw [hg]
    · change (e (g z)).im = z.2.val
      rw [hg]
  · exact (((Complex.continuous_re.comp he.continuous).comp continuous_subtype_val).subtype_mk _).prodMk
      (((Complex.continuous_im.comp he.continuous).comp continuous_subtype_val).subtype_mk _)
  · apply Continuous.subtype_mk
    apply he.continuous_iff.mpr
    have h₁ := Complex.continuous_ofReal.comp (continuous_subtype_val.comp (continuous_fst : Continuous (Prod.fst : Ioo a b × Ioo c d → Ioo a b)))
    have h₂ := Complex.continuous_ofReal.comp (continuous_subtype_val.comp (continuous_snd : Continuous (Prod.snd : Ioo a b × Ioo c d → Ioo c d)))
    apply (h₁.add (h₂.mul (continuous_const (y := Complex.I)))).congr
    intro z
    rw [Function.comp_apply,hg]
    exact Complex.ext (by simp) (by simp)

@[simp]
theorem complexRectangleHomeomorph_fst_val (a b c d : ℝ) (e : S → ℂ)
    (he : Topology.IsEmbedding e)
    (hRange : {z : ℂ | z.re ∈ Ioo a b ∧ z.im ∈ Ioo c d} ⊆ range e)
    (s : {s : S // (e s).re ∈ Ioo a b ∧ (e s).im ∈ Ioo c d}) :
    ((complexRectangleHomeomorph a b c d e he hRange s).1 : ℝ) = (e s.val).re := rfl

@[simp]
theorem complexRectangleHomeomorph_snd_val (a b c d : ℝ) (e : S → ℂ)
    (he : Topology.IsEmbedding e)
    (hRange : {z : ℂ | z.re ∈ Ioo a b ∧ z.im ∈ Ioo c d} ⊆ range e)
    (s : {s : S // (e s).re ∈ Ioo a b ∧ (e s).im ∈ Ioo c d}) :
    ((complexRectangleHomeomorph a b c d e he hRange s).2 : ℝ) = (e s.val).im := rfl

#print axioms complexRectangleHomeomorph

end
end Mumford.Cubic
