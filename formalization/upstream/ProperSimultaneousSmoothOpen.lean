import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! A single open neighborhood of a fibre works for all the proper strata of a finite boundary. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- Properness allows the same base neighborhood for a finite collection
of morphisms whose fibres lie in their respective smooth loci. -/
theorem exists_simultaneous_smooth_open {Y : Scheme.{0}} {ι : Type} [Finite ι]
    {X : ι → Scheme.{0}} (f : ∀ i, X i ⟶ Y)
    [∀ i, IsProper (f i)] [∀ i, LocallyOfFinitePresentation (f i)] {s : Y}
    (h : ∀ i (x : X i), f i x = s → x ∈ (f i).smoothLocus)
    (W : Y.Opens) (hW : s ∈ W) :
    ∃ U : Y.Opens, U ≤ W ∧ s ∈ U ∧ ∀ i, Smooth ((f i) ∣_ U) := by
  let Z (i : ι) : Set Y := (f i) '' ((f i).smoothLocus : Set (X i))ᶜ
  have hZ (i : ι) : IsClosed (Z i) := (f i).isClosedMap _ (f i).smoothLocus.isOpen.isClosed_compl
  have hBad : IsClosed (⋃ i, Z i) := isClosed_iUnion_of_finite hZ
  let U : Y.Opens := W ⊓ ⟨(⋃ i, Z i)ᶜ,hBad.isOpen_compl⟩
  have hs : s ∈ U := by
    refine ⟨hW,?_⟩
    change s ∉ ⋃ i, Z i
    rw [Set.mem_iUnion]
    rintro ⟨i,x,hx,he⟩
    exact hx (h i x he)
  refine ⟨U,inf_le_left,hs,?_⟩
  intro i
  have hpre : (f i) ⁻¹ᵁ U ≤ (f i).smoothLocus := by
    intro x hx
    apply not_not.mp
    intro hn
    have hx' : f i x ∉ ⋃ j, Z j := hx.2
    exact hx' (Set.mem_iUnion.mpr ⟨i,x,hn,rfl⟩)
  have hSmooth : Smooth (((f i) ∣_ U) ≫ U.ι) := by
    rw [morphismRestrict_ι]
    apply Scheme.Hom.smoothLocus_eq_top_iff.mp
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique (fun x _ => hpre x.property)
  have hpb : IsPullback (𝟙 ((f i) ⁻¹ᵁ U).toScheme) ((f i) ∣_ U) (((f i) ∣_ U) ≫ U.ι) U.ι :=
    IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  exact MorphismProperty.of_isPullback hpb hSmooth

#print axioms exists_simultaneous_smooth_open

end
end MumfordUpstream
