import MumfordUpstream.MiddleSlotSets
import Mathlib.Data.Finset.Sort

/-! Rotation and complement of the ordered middle basis coordinates. -/

namespace MumfordUpstream.MiddleDegreeShuffle

open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.CovectorProduct.CM.Construction

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3400
set_option maxHeartbeats 2200000

variable {n : ℕ}

def rotatedSlots (s : Finset (Fin (n+n))) := s.map (allPlaneFlip n).toEmbedding

@[simp] theorem mem_rotatedSlots {s : Finset (Fin (n+n))} {i : Fin (n+n)} :
    i ∈ rotatedSlots s ↔ allPlaneFlip n i ∈ s := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := Finset.mem_map.mp h
    change allPlaneFlip n j = i at he
    rw [← he, allPlaneFlip_twice]
    exact hj
  · intro hi
    exact Finset.mem_map.mpr ⟨allPlaneFlip n i, hi, allPlaneFlip_twice i⟩

@[simp] theorem rotatedSlots_card (s : Finset (Fin (n+n))) : (rotatedSlots s).card = s.card :=
  Finset.card_map _

@[simp] theorem fullPlanes_rotatedSlots (s : Finset (Fin (n+n))) :
    fullPlanes (rotatedSlots s) = fullPlanes s := by
  ext i
  simp [fullPlanes, and_comm]

@[simp] theorem emptyPlanes_rotatedSlots (s : Finset (Fin (n+n))) :
    emptyPlanes (rotatedSlots s) = emptyPlanes s := by
  ext i
  simp [emptyPlanes, and_comm]

@[simp] theorem fullPlanes_compl (s : Finset (Fin (n+n))) : fullPlanes sᶜ = emptyPlanes s := by
  ext i
  simp [fullPlanes, emptyPlanes]

theorem singleSlots_rotatedSlots_eq_compl (s : Finset (Fin (n+n))) :
    singleSlots (rotatedSlots s) = singleSlots sᶜ := by
  ext i
  simp only [singleSlots, Finset.mem_filter, mem_rotatedSlots, Finset.mem_compl,
    allPlaneFlip_twice]
  tauto

def flipOnlySingletons (s : Finset (Fin (n+n))) (i : Fin (n+n)) : Fin (n+n) :=
  if plane i ∈ fullPlanes s then i else allPlaneFlip n i

private theorem allPlaneFlip_plane (i : Fin (n+n)) :
    plane (allPlaneFlip n i) = plane i := by
  rcases slot_cases i with ⟨j,rfl⟩ | ⟨j,rfl⟩ <;> simp

theorem flipOnlySingletons_plane (s : Finset (Fin (n+n))) (i : Fin (n+n)) :
    plane (flipOnlySingletons s i) = plane i := by
  simp [flipOnlySingletons, apply_ite plane, allPlaneFlip_plane]

private theorem all_members_of_fullPlane (s : Finset (Fin (n+n))) (j : Fin n)
    (hj : j ∈ fullPlanes s) (u : Fin 2) : pairedIndex n (u,j) ∈ s := by
  simp only [fullPlanes, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  fin_cases u
  · exact hj.1
  · exact hj.2

theorem flipOnlySingletons_mem_rotatedSlots (s : Finset (Fin (n+n))) {i : Fin (n+n)}
    (hi : i ∈ s) : flipOnlySingletons s i ∈ rotatedSlots s := by
  rw [mem_rotatedSlots, flipOnlySingletons]
  split_ifs with h
  · rcases slot_cases i with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · rw [plane_even] at h
      exact allPlaneFlip_even j ▸ all_members_of_fullPlane s j h 1
    · rw [plane_odd] at h
      exact allPlaneFlip_odd j ▸ all_members_of_fullPlane s j h 0
  · rwa [allPlaneFlip_twice]

private theorem finval_plane_bounds (i : Fin (n+n)) :
    2*(plane i).val ≤ i.val ∧ i.val ≤ 2*(plane i).val+1 := by
  rcases slot_cases i with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · simp [even, pairedIndex_val, plane]
  · simp only [odd, pairedIndex_val, Fin.val_one, plane, Equiv.symm_apply_apply]
    omega

/-- Flipping the single real coordinate in each singly occupied plane
does not change the order of the selected basis tuple. -/
theorem flipOnlySingletons_strictMonoOn (s : Finset (Fin (n+n))) :
    StrictMonoOn (flipOnlySingletons s) (s : Set (Fin (n+n))) := by
  intro i hi j hj hij
  by_cases h : plane i = plane j
  · have hfull : plane i ∈ fullPlanes s := by
      rcases slot_cases i with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
        rcases slot_cases j with ⟨b,rfl⟩ | ⟨b,rfl⟩ <;>
        simp only [plane_even, plane_odd] at h <;> subst b
      · exact (lt_irrefl _ hij).elim
      · simp only [plane_even, fullPlanes, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hi,hj⟩
      · simp only [plane_odd, fullPlanes, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hj,hi⟩
      · exact (lt_irrefl _ hij).elim
    rwa [flipOnlySingletons, flipOnlySingletons, if_pos hfull, if_pos (h ▸ hfull)]
  · have h₁ := finval_plane_bounds i
    have h₂ := finval_plane_bounds j
    have h₃ := finval_plane_bounds (flipOnlySingletons s i)
    have h₄ := finval_plane_bounds (flipOnlySingletons s j)
    rw [flipOnlySingletons_plane] at h₃ h₄
    change i.val < j.val at hij
    change (flipOnlySingletons s i).val < (flipOnlySingletons s j).val
    have hne : (plane i).val ≠ (plane j).val := fun hh => h (Fin.ext hh)
    omega

theorem orderedSlots_rotatedSlots {s : Finset (Fin (n+n))} {m : ℕ} (hs : s.card = m) :
    ((rotatedSlots s).orderEmbOfFin (by simpa using hs) : Fin m → Fin (n+n)) =
      flipOnlySingletons s ∘ s.orderEmbOfFin hs := by
  symm
  apply Finset.orderEmbOfFin_unique
  · intro i
    exact flipOnlySingletons_mem_rotatedSlots s (s.orderEmbOfFin_mem hs i)
  · intro i j hij
    exact flipOnlySingletons_strictMonoOn s (s.orderEmbOfFin_mem hs i) (s.orderEmbOfFin_mem hs j)
      ((s.orderEmbOfFin hs).strictMono hij)

#print axioms orderedSlots_rotatedSlots
#print axioms singleSlots_rotatedSlots_eq_compl

private theorem rotation_reorder_at (s : Finset (Fin (n+n))) (i : Fin (n+n)) :
    flipDoublePlanes (fullPlanes s) (flipOnlySingletons s i) = allPlaneFlip n i := by
  rcases slot_cases i with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · by_cases hj : j ∈ fullPlanes s
    · rw [flipOnlySingletons, plane_even, if_pos hj, allPlaneFlip_even]
      exact flipDoublePlanes_apply_even_of_mem _ hj
    · rw [flipOnlySingletons, plane_even, if_neg hj, allPlaneFlip_even]
      exact flipDoublePlanes_apply_of_notMem _ hj 1
  · by_cases hj : j ∈ fullPlanes s
    · rw [flipOnlySingletons, plane_odd, if_pos hj, allPlaneFlip_odd]
      exact flipDoublePlanes_apply_odd_of_mem _ hj
    · rw [flipOnlySingletons, plane_odd, if_neg hj, allPlaneFlip_odd]
      exact flipDoublePlanes_apply_of_notMem _ hj 0

/-- Sorting the rotated tuple only reverses the two coordinates in the
doubly occupied planes. -/
theorem orderedSlots_rotated_permutation (s : Finset (Fin (n+n))) {m : ℕ}
    (hs : s.card = m) :
    ∃ δ : Equiv.Perm (Fin m), δ.sign = (-1 : ℤˣ)^(fullPlanes s).card ∧
      ∀ i, allPlaneFlip n (s.orderEmbOfFin hs i) =
        (rotatedSlots s).orderEmbOfFin (by simpa using hs) (δ i) := by
  let s' := rotatedSlots s
  let D := fullPlanes s
  have hs' : s'.card = m := (rotatedSlots_card s).trans hs
  have hmem : ∀ j ∈ D, ∀ u : Fin 2, pairedIndex n (u,j) ∈ s' := by
    intro j hj u
    have hj' : j ∈ fullPlanes s' := by simpa [s',D] using hj
    exact all_members_of_fullPlane s' j hj' u
  have hinv (j : Fin (n+n)) : flipDoublePlanes D j ∈ s' ↔ j ∈ s' := by
    obtain ⟨⟨u,k⟩,rfl⟩ := (pairedIndex n).surjective j
    by_cases hk : k ∈ D
    · fin_cases u
      · change flipDoublePlanes D (pairedIndex n (0,k)) ∈ s' ↔ pairedIndex n (0,k) ∈ s'
        rw [flipDoublePlanes_apply_even_of_mem D hk]
        exact iff_of_true (hmem k hk 1) (hmem k hk 0)
      · change flipDoublePlanes D (pairedIndex n (1,k)) ∈ s' ↔ pairedIndex n (1,k) ∈ s'
        rw [flipDoublePlanes_apply_odd_of_mem D hk]
        exact iff_of_true (hmem k hk 0) (hmem k hk 1)
    · rw [flipDoublePlanes_apply_of_notMem D hk u]
  let e := (s'.orderIsoOfFin hs').toEquiv
  let δ := e.symm.permCongr (Equiv.Perm.subtypePerm (flipDoublePlanes D) hinv)
  refine ⟨δ, flipDoublePlanes_subtype_sign D s' hs' hmem, ?_⟩
  intro i
  have hδ : s'.orderEmbOfFin hs' (δ i) = flipDoublePlanes D (s'.orderEmbOfFin hs' i) := by
    change (e (e.symm ((Equiv.Perm.subtypePerm (flipDoublePlanes D) hinv) (e i)))).val =
      flipDoublePlanes D (e i).val
    rw [Equiv.apply_symm_apply]
    rfl
  rw [hδ]
  have hsort := congrFun (orderedSlots_rotatedSlots (s := s) hs) i
  rw [hsort]
  exact (rotation_reorder_at s (s.orderEmbOfFin hs i)).symm

#print axioms orderedSlots_rotated_permutation

end
end MumfordUpstream.MiddleDegreeShuffle
