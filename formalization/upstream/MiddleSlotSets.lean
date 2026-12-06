import MumfordUpstream.DoublePlaneSlotSign
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card

/-! Occupancy of the complex planes of an interleaved real basis. -/

namespace MumfordUpstream.MiddleDegreeShuffle

open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.CovectorProduct.CM.Construction
open scoped BigOperators
set_option maxHeartbeats 1200000

variable {n : ℕ}

abbrev even (n : ℕ) (j : Fin n) : Fin (n+n) := pairedIndex n (0,j)
abbrev odd (n : ℕ) (j : Fin n) : Fin (n+n) := pairedIndex n (1,j)

def allPlaneFlip (n : ℕ) : Equiv.Perm (Fin (n+n)) :=
  (pairedIndex n).permCongr (Equiv.prodCongr (Equiv.swap 0 1) (Equiv.refl _))

@[simp] theorem allPlaneFlip_even (j : Fin n) : allPlaneFlip n (even n j) = odd n j := by
  simp [allPlaneFlip]

@[simp] theorem allPlaneFlip_odd (j : Fin n) : allPlaneFlip n (odd n j) = even n j := by
  simp [allPlaneFlip]

theorem slot_cases (i : Fin (n+n)) :
    (∃ j, i = even n j) ∨ (∃ j, i = odd n j) := by
  obtain ⟨⟨u,j⟩, rfl⟩ := (pairedIndex n).surjective i
  fin_cases u
  · exact Or.inl ⟨j,rfl⟩
  · exact Or.inr ⟨j,rfl⟩

@[simp] theorem allPlaneFlip_twice (i : Fin (n+n)) :
    allPlaneFlip n (allPlaneFlip n i) = i := by
  rcases slot_cases i with ⟨j,rfl⟩ | ⟨j,rfl⟩ <;> simp

def fullPlanes (s : Finset (Fin (n+n))) : Finset (Fin n) :=
  Finset.univ.filter fun j => even n j ∈ s ∧ odd n j ∈ s

def emptyPlanes (s : Finset (Fin (n+n))) : Finset (Fin n) :=
  Finset.univ.filter fun j => even n j ∉ s ∧ odd n j ∉ s

def singleSlots (s : Finset (Fin (n+n))) : Finset (Fin (n+n)) :=
  s.filter fun i => allPlaneFlip n i ∉ s

def plane (i : Fin (n+n)) : Fin n := ((pairedIndex n).symm i).2

@[simp] theorem plane_even (j : Fin n) : plane (even n j) = j := by simp [plane]
@[simp] theorem plane_odd (j : Fin n) : plane (odd n j) = j := by simp [plane]

def planePairs (t : Finset (Fin n)) : Finset (Fin (n+n)) :=
  ((Finset.univ : Finset (Fin 2)) ×ˢ t).map (pairedIndex n).toEmbedding

@[simp] theorem even_mem_planePairs {j : Fin n} {t : Finset (Fin n)} :
    even n j ∈ planePairs t ↔ j ∈ t := by
  simp [planePairs, Finset.mem_map]

@[simp] theorem odd_mem_planePairs {j : Fin n} {t : Finset (Fin n)} :
    odd n j ∈ planePairs t ↔ j ∈ t := by
  simp [planePairs, Finset.mem_map]

@[simp] theorem planePairs_card (t : Finset (Fin n)) :
    (planePairs t).card = 2*t.card := by simp [planePairs, Finset.card_product]

/-- The middle set is the disjoint union of one slot for each
singly occupied plane and the two slots of each doubly occupied plane. -/
theorem slots_union (s : Finset (Fin (n+n))) :
    singleSlots s ∪ planePairs (fullPlanes s) = s := by
  ext i
  rcases slot_cases i with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · simp only [Finset.mem_union, singleSlots, fullPlanes, Finset.mem_filter, allPlaneFlip_even,
      even_mem_planePairs, Finset.mem_univ, true_and]
    tauto
  · simp only [Finset.mem_union, singleSlots, fullPlanes, Finset.mem_filter, allPlaneFlip_odd,
      odd_mem_planePairs, Finset.mem_univ, true_and]
    tauto

theorem disjoint_singleSlots_pairs (s : Finset (Fin (n+n))) (t : Finset (Fin n))
    (h : t ⊆ fullPlanes s ∪ emptyPlanes s) :
    Disjoint (singleSlots s) (planePairs t) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  rcases slot_cases i with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · simp only [singleSlots, Finset.mem_filter, allPlaneFlip_even] at hi
    have hj' := h (even_mem_planePairs.mp hj)
    simp only [Finset.mem_union, fullPlanes, emptyPlanes, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
    tauto
  · simp only [singleSlots, Finset.mem_filter, allPlaneFlip_odd] at hi
    have hj' := h (odd_mem_planePairs.mp hj)
    simp only [Finset.mem_union, fullPlanes, emptyPlanes, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
    tauto

/-- The unoccupied planes are complementary to the doubly occupied
planes among all planes with no singleton slot. -/
theorem planeOccupancy_partition (s : Finset (Fin (n+n))) :
    fullPlanes s ∪ emptyPlanes s = ((singleSlots s).image plane)ᶜ := by
  classical
  ext j
  have hsingle : j ∈ (singleSlots s).image plane ↔
      (even n j ∈ s ∧ odd n j ∉ s) ∨ (odd n j ∈ s ∧ even n j ∉ s) := by
    constructor
    · intro h
      obtain ⟨i,hi,hie⟩ := Finset.mem_image.mp h
      rcases slot_cases i with ⟨k,rfl⟩ | ⟨k,rfl⟩
      · rw [plane_even] at hie
        subst k
        left
        simpa [singleSlots] using hi
      · rw [plane_odd] at hie
        subst k
        right
        simpa [singleSlots] using hi
    · intro h
      rcases h with h | h
      · exact Finset.mem_image.mpr ⟨even n j, (by simpa [singleSlots] using h), plane_even j⟩
      · exact Finset.mem_image.mpr ⟨odd n j, (by simpa [singleSlots] using h), plane_odd j⟩
  simp only [Finset.mem_union, fullPlanes, emptyPlanes, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_compl, hsingle]
  tauto

private theorem plane_injective_singleSlots (s : Finset (Fin (n+n))) :
    Set.InjOn plane (singleSlots s : Set (Fin (n+n))) := by
  intro i hi j hj hij
  change i ∈ singleSlots s at hi
  change j ∈ singleSlots s at hj
  rcases slot_cases i with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
    rcases slot_cases j with ⟨b,rfl⟩ | ⟨b,rfl⟩ <;>
    simp only [plane_even, plane_odd] at hij <;> subst b
  · rfl
  · simp only [singleSlots, Finset.mem_filter, allPlaneFlip_even, allPlaneFlip_odd] at hi hj
    exact (hi.2 hj.1).elim
  · simp only [singleSlots, Finset.mem_filter, allPlaneFlip_even, allPlaneFlip_odd] at hi hj
    exact (hi.2 hj.1).elim
  · rfl

theorem neutralPlanes_card (s : Finset (Fin (n+n))) (hs : s.card = n) :
    (fullPlanes s ∪ emptyPlanes s).card = 2*(fullPlanes s).card := by
  classical
  have hd := disjoint_singleSlots_pairs s (fullPlanes s) Finset.subset_union_left
  have h := congrArg Finset.card (slots_union s)
  rw [Finset.card_union_of_disjoint hd, planePairs_card, hs] at h
  rw [planeOccupancy_partition, Finset.card_compl, Fintype.card_fin,
    Finset.card_image_of_injOn (plane_injective_singleSlots s)]
  omega

theorem fullPlanes_le_two (s : Finset (Fin 10)) (h : s.card = 5) :
    (fullPlanes (n := 5) s).card ≤ 2 := by
  have hd := disjoint_singleSlots_pairs (n := 5) s (fullPlanes (n := 5) s) Finset.subset_union_left
  have hc := congrArg Finset.card (slots_union (n := 5) s)
  rw [Finset.card_union_of_disjoint hd, planePairs_card, h] at hc
  omega

#print axioms neutralPlanes_card
#print axioms fullPlanes_le_two

end MumfordUpstream.MiddleDegreeShuffle
