import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Fin

/-! The sign of an increasing two-block shuffle on finitely many slots. -/

namespace MumfordUpstream.MiddleDegreeShuffle

set_option maxRecDepth 3200
set_option maxHeartbeats 1400000

private def inversions {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  (Finset.Ioi i).filter fun j => σ j < σ i

private theorem sign_eq_pow_inversions {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.sign = (-1 : ℤˣ) ^ ∑ i, (inversions σ i).card := by
  rw [σ.sign_eq_prod_prod_Ioi, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_const, inversions, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j hj
  have hne : σ j ≠ σ i := fun h => (ne_of_gt (Finset.mem_Ioi.mp hj)) (σ.injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · simp [h, not_lt_of_ge h.le]
  · simp [h, not_lt_of_ge h.le]

private theorem prevImages_eq {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (hs : ∀ ⦃i j : Fin n⦄, i < j → j.val < k ∨ k ≤ i.val → σ i < σ j)
    (i : Fin n) (hi : i.val < k) :
    (Finset.Iio (σ i)).map σ.symm.toEmbedding = Finset.Iio i ∪ inversions σ i := by
  ext j
  simp only [Finset.mem_map, Finset.mem_Iio, Equiv.toEmbedding_apply, Equiv.symm_apply_eq,
    exists_eq_right, Finset.mem_union, inversions, Finset.mem_filter, Finset.mem_Ioi]
  constructor
  · intro h
    rcases lt_trichotomy j i with hji | hji | hji
    · exact Or.inl hji
    · simpa [hji] using h
    · exact Or.inr ⟨hji, h⟩
  · rintro (h | ⟨_, h⟩)
    · exact hs h (Or.inl hi)
    · exact h

private theorem inversions_card {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (hs : ∀ ⦃i j : Fin n⦄, i < j → j.val < k ∨ k ≤ i.val → σ i < σ j)
    (i : Fin n) :
    (inversions σ i).card = if i.val < k then (σ i).val - i.val else 0 := by
  by_cases hi : i.val < k
  · have h := congrArg Finset.card (prevImages_eq σ hs i hi)
    have hd : Disjoint (Finset.Iio i) (inversions σ i) := by
      rw [Finset.disjoint_left]
      intro j hj h'
      exact (not_lt_of_ge (Finset.mem_Iio.mp hj).le)
        (Finset.mem_Ioi.mp (Finset.mem_filter.mp h').1)
    rw [Finset.card_map, Finset.card_union_of_disjoint hd, Fin.card_Iio, Fin.card_Iio] at h
    rw [if_pos hi, h, Nat.add_sub_cancel_left]
  · rw [if_neg hi, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hji, h⟩ := Finset.mem_filter.mp hj
    exact (not_lt_of_ge (hs (Finset.mem_Ioi.mp hji) (Or.inr (Nat.le_of_not_gt hi))).le) h

/-- In a two-block shuffle only the first block contributes inversions.
Its entry at position i contributes σ i minus i inversions. -/
theorem twoBlockShuffle_sign {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (hs : ∀ ⦃i j : Fin n⦄, i < j → j.val < k ∨ k ≤ i.val → σ i < σ j) :
    σ.sign = (-1 : ℤˣ) ^ ∑ i, (if i.val < k then (σ i).val - i.val else 0) := by
  rw [sign_eq_pow_inversions σ]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => inversions_card σ hs i)

#print axioms twoBlockShuffle_sign


private theorem card_compl_five (s : Finset (Fin 10)) (h : s.card = 5) : sᶜ.card = 5 := by
  rw [Finset.card_compl, Fintype.card_fin, h]

/-- For the increasing shuffle defined by a five-element coordinate
set, its sign is the parity of the sum of the selected labels. -/
theorem orderedMiddleShuffle_sign (s : Finset (Fin 10)) (h : s.card = 5)
    (σ : Equiv.Perm (Fin 10))
    (h₀ : ∀ i : Fin 5, σ (Fin.castAdd 5 i) = s.orderEmbOfFin h i)
    (h₁ : ∀ i : Fin 5, σ (Fin.natAdd 5 i) = sᶜ.orderEmbOfFin (card_compl_five s h) i) :
    σ.sign = (-1 : ℤˣ) ^ (∑ i ∈ s, i.val) := by
  have hmono ⦃i j : Fin 10⦄ (hij : i < j) (hcase : j.val < 5 ∨ 5 ≤ i.val) :
      σ i < σ j := by
    rcases hcase with hj | hi
    · have hi : i.val < 5 := Nat.lt_trans hij hj
      let i' : Fin 5 := ⟨i.val, hi⟩
      let j' : Fin 5 := ⟨j.val, hj⟩
      change σ (Fin.castAdd 5 i') < σ (Fin.castAdd 5 j')
      rw [h₀, h₀]
      exact (s.orderEmbOfFin h).strictMono (show i' < j' from hij)
    · have hj : 5 ≤ j.val := Nat.le_trans hi hij.le
      let i' : Fin 5 := ⟨i.val-5, by omega⟩
      let j' : Fin 5 := ⟨j.val-5, by omega⟩
      have hie : Fin.natAdd 5 i' = i := by apply Fin.ext; change 5 + (i.val-5) = i.val; omega
      have hje : Fin.natAdd 5 j' = j := by apply Fin.ext; change 5 + (j.val-5) = j.val; omega
      rw [← hie, ← hje, h₁, h₁]
      apply (sᶜ.orderEmbOfFin (card_compl_five s h)).strictMono
      change i.val-5 < j.val-5
      change i.val < j.val at hij
      omega
  have hsmall (i : Fin 5) : i.val ≤ (σ (Fin.castAdd 5 i)).val := by
    have hc := congrArg Finset.card
      (prevImages_eq σ hmono (Fin.castAdd 5 i) (show (Fin.castAdd 5 i).val < 5 from i.isLt))
    have hd : Disjoint (Finset.Iio (Fin.castAdd 5 i)) (inversions σ (Fin.castAdd 5 i)) := by
      rw [Finset.disjoint_left]
      intro j hj h'
      exact (not_lt_of_ge (Finset.mem_Iio.mp hj).le)
        (Finset.mem_Ioi.mp (Finset.mem_filter.mp h').1)
    rw [Finset.card_map, Finset.card_union_of_disjoint hd, Fin.card_Iio, Fin.card_Iio] at hc
    change (σ (Fin.castAdd 5 i)).val = i.val + _ at hc
    omega
  have hsum : (∑ i : Fin 10, (if i.val < 5 then (σ i).val - i.val else 0)) + 10 =
      ∑ i ∈ s, i.val := by
    rw [Fin.sum_univ_add (a := 5) (b := 5)
      (fun i : Fin (5+5) => if i.val < 5 then (σ i).val - i.val else 0)]
    have hleft : (∑ i : Fin 5, if (Fin.castAdd 5 i).val < 5 then (σ (Fin.castAdd 5 i)).val -
        (Fin.castAdd 5 i).val else 0) =
        ∑ i : Fin 5, ((σ (Fin.castAdd 5 i)).val - i.val) := by
      exact Finset.sum_congr rfl (fun i _ => if_pos i.isLt)
    have hright : (∑ i : Fin 5, if (Fin.natAdd 5 i).val < 5 then (σ (Fin.natAdd 5 i)).val -
        (Fin.natAdd 5 i).val else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact if_neg (by change ¬5 + i.val < 5; omega)
    rw [hleft, hright, add_zero]
    have hsumSub : (∑ i : Fin 5, ((σ (Fin.castAdd 5 i)).val - i.val + i.val)) =
        ∑ i : Fin 5, (σ (Fin.castAdd 5 i)).val :=
      Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hsmall i))
    rw [Finset.sum_add_distrib] at hsumSub
    have hvals : (∑ i : Fin 5, i.val) = 10 := by decide
    rw [hvals] at hsumSub
    rw [hsumSub, ← s.map_orderEmbOfFin_univ h, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _
    rw [h₀]
    rfl
  rw [twoBlockShuffle_sign σ hmono, ← hsum, pow_add]
  rw [show (-1 : ℤˣ)^10 = 1 by decide, mul_one]

#print axioms orderedMiddleShuffle_sign

end MumfordUpstream.MiddleDegreeShuffle
