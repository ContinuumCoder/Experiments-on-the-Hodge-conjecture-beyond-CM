import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Properties

/-! A dominant morphism of finite presentation has an open part of its
image on an irreducible target. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory Set TopologicalSpace Topology

noncomputable section

/-- A dense constructible subset of an irreducible space contains a
nonempty open. -/
theorem exists_open_subset_of_dense_constructible {α : Type*} [TopologicalSpace α]
    [IrreducibleSpace α] {s : Set α} (hs : IsConstructible s) (hd : Dense s) :
    ∃ U : Set α, IsOpen U ∧ U.Nonempty ∧ U ⊆ s := by
  let property (t : Set α) := Dense t → ∃ U : Set α, IsOpen U ∧ U.Nonempty ∧ U ⊆ t
  have h : property s := by
    refine IsConstructible.empty_union_induction (p := fun t _ => property t) ?_ ?_ ?_ hs
    · intro U ho _ h
      exact ⟨U, ho, h.nonempty, Subset.rfl⟩
    · intro s _ t _ hs ht hst
      have hCover : (Set.univ : Set α) ⊆ closure s ∪ closure t := by
        rw [← closure_union, hst.closure_eq]
      have hPre : IsPreirreducible (Set.univ : Set α) := PreirreducibleSpace.isPreirreducible_univ
      rcases (isPreirreducible_iff_isClosed_union_isClosed.mp hPre)
        (closure s) (closure t) isClosed_closure isClosed_closure hCover with h | h
      · have hsDense : Dense s := dense_iff_closure_eq.mpr (Subset.antisymm (subset_univ _) h)
        obtain ⟨U, ho, hn, hu⟩ := hs hsDense
        exact ⟨U, ho, hn, hu.trans subset_union_left⟩
      · have htDense : Dense t := dense_iff_closure_eq.mpr (Subset.antisymm (subset_univ _) h)
        obtain ⟨U, ho, hn, hu⟩ := ht htDense
        exact ⟨U, ho, hn, hu.trans subset_union_right⟩
    · intro t _ ht hDense
      have hNotDense : ¬ Dense t := by
        intro h
        obtain ⟨U, hU, hn, hu⟩ := ht h
        obtain ⟨x, hx, hxc⟩ := hDense.inter_open_nonempty U hU hn
        exact hxc (hu hx)
      refine ⟨(closure t)ᶜ, isClosed_closure.isOpen_compl, ?_,
        compl_subset_compl.mpr subset_closure⟩
      exact Set.nonempty_compl.mpr (fun h => hNotDense (dense_iff_closure_eq.mpr h))
  exact h hd

/-- The image of a dominant morphism of finite presentation contains a
nonempty scheme open, by Chevalley's theorem. -/
theorem exists_nonempty_open_subset_of_dominant_image {X Y : Scheme}
    (f : X ⟶ Y) [IsDominant f] [LocallyOfFinitePresentation f] [QuasiCompact f]
    [CompactSpace Y] [QuasiSeparatedSpace Y] [IrreducibleSpace Y] :
    ∃ U : Y.Opens, U ≠ ⊥ ∧ (U : Set Y) ⊆ Set.range f := by
  have h : IsConstructible (Set.range f) := by
    rw [← Set.image_univ]
    exact f.isConstructible_image IsConstructible.univ
  obtain ⟨U, hOpen, hNonempty, hSubset⟩ := exists_open_subset_of_dense_constructible h f.denseRange
  exact ⟨⟨U, hOpen⟩, (Opens.ne_bot_iff_nonempty _).mpr hNonempty, hSubset⟩

/-- In particular, the generic fiber of the dominant morphism is
nonempty. -/
theorem genericPoint_mem_range_of_dominant {X Y : Scheme} (f : X ⟶ Y)
    [IsDominant f] [LocallyOfFinitePresentation f] [QuasiCompact f]
    [CompactSpace Y] [QuasiSeparatedSpace Y] [AlgebraicGeometry.IsIntegral Y] :
    genericPoint Y ∈ Set.range f := by
  obtain ⟨U, hU, hImage⟩ := exists_nonempty_open_subset_of_dominant_image f
  have hDense : Dense ({genericPoint Y} : Set Y) := dense_iff_closure_eq.mpr (genericPoint_closure Y)
  obtain ⟨x, hx, hxη⟩ := hDense.inter_open_nonempty (U : Set Y) U.isOpen
    ((U.ne_bot_iff_nonempty).mp hU)
  exact hImage ((Set.mem_singleton_iff.mp hxη) ▸ hx)

#print axioms exists_open_subset_of_dense_constructible
#print axioms exists_nonempty_open_subset_of_dominant_image
#print axioms genericPoint_mem_range_of_dominant

end
end Mumford.Betti
