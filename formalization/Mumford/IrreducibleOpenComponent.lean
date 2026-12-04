import Mathlib.Topology.Irreducible

/-! An irreducible open meets a unique irreducible component. -/

namespace Mumford

open Set

theorem component_eq_closure_of_irreducible_open
    {X : Type*} [TopologicalSpace X] {C U : Set X}
    (hC : C ∈ irreducibleComponents X) (hU : IsOpen U)
    (hirr : IsIrreducible U) (hmeet : (C ∩ U).Nonempty) :
    C = closure U := by
  have hDense : C ⊆ closure (C ∩ U) :=
    subset_closure_inter_of_isPreirreducible_of_isOpen hC.1.2 hU hmeet
  have hLe : C ⊆ closure U := hDense.trans (closure_mono inter_subset_right)
  exact hLe.antisymm (hC.2 hirr.closure hLe)

theorem exists_unique_component_meeting_irreducible_open
    {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsOpen U) (hirr : IsIrreducible U) :
    ∃! C, C ∈ irreducibleComponents X ∧ (C ∩ U).Nonempty := by
  obtain ⟨C,hC,hUC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible U hirr
  have hmeet : (C ∩ U).Nonempty :=
    hirr.1.mono (fun _ h => ⟨hUC h,h⟩)
  refine ⟨C,⟨hC,hmeet⟩,fun C' hC' => ?_⟩
  rw [component_eq_closure_of_irreducible_open hC'.1 hU hirr hC'.2,
    component_eq_closure_of_irreducible_open hC hU hirr hmeet]

#print axioms component_eq_closure_of_irreducible_open
#print axioms exists_unique_component_meeting_irreducible_open

end Mumford
