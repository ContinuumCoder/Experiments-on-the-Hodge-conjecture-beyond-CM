import MumfordUpstream.MiddleDegreeShuffle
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

private theorem card_compl_middle {n : ℕ} (s : Finset (Fin (n+n))) (h : s.card = n) : sᶜ.card = n := by
  rw [Finset.card_compl, Fintype.card_fin, h]
  omega

/-- For the increasing shuffle defined by a middle-degree coordinate set
with even initial-block index sum, its sign is the parity of the sum of the selected labels. -/
theorem orderedMiddleShuffle_sign_of_even {n : ℕ}
    (hEven : Even (∑ i : Fin n, i.val)) (s : Finset (Fin (n+n))) (h : s.card = n)
    (σ : Equiv.Perm (Fin (n+n)))
    (h₀ : ∀ i : Fin n, σ (Fin.castAdd n i) = s.orderEmbOfFin h i)
    (h₁ : ∀ i : Fin n, σ (Fin.natAdd n i) = sᶜ.orderEmbOfFin (card_compl_middle s h) i) :
    σ.sign = (-1 : ℤˣ) ^ (∑ i ∈ s, i.val) := by
  have hmono ⦃i j : Fin (n+n)⦄ (hij : i < j) (hcase : j.val < n ∨ n ≤ i.val) :
      σ i < σ j := by
    rcases hcase with hj | hi
    · have hi : i.val < n := Nat.lt_trans hij hj
      let i' : Fin n := ⟨i.val, hi⟩
      let j' : Fin n := ⟨j.val, hj⟩
      change σ (Fin.castAdd n i') < σ (Fin.castAdd n j')
      rw [h₀, h₀]
      exact (s.orderEmbOfFin h).strictMono (show i' < j' from hij)
    · have hj : n ≤ j.val := Nat.le_trans hi hij.le
      let i' : Fin n := ⟨i.val-n, by omega⟩
      let j' : Fin n := ⟨j.val-n, by omega⟩
      have hie : Fin.natAdd n i' = i := by apply Fin.ext; change n + (i.val-n) = i.val; omega
      have hje : Fin.natAdd n j' = j := by apply Fin.ext; change n + (j.val-n) = j.val; omega
      rw [← hie, ← hje, h₁, h₁]
      apply (sᶜ.orderEmbOfFin (card_compl_middle s h)).strictMono
      change i.val-n < j.val-n
      change i.val < j.val at hij
      omega
  have hsmall (i : Fin n) : i.val ≤ (σ (Fin.castAdd n i)).val := by
    have hc := congrArg Finset.card
      (prevImages_eq σ hmono (Fin.castAdd n i) (show (Fin.castAdd n i).val < n from i.isLt))
    have hd : Disjoint (Finset.Iio (Fin.castAdd n i)) (inversions σ (Fin.castAdd n i)) := by
      rw [Finset.disjoint_left]
      intro j hj h'
      exact (not_lt_of_ge (Finset.mem_Iio.mp hj).le)
        (Finset.mem_Ioi.mp (Finset.mem_filter.mp h').1)
    rw [Finset.card_map, Finset.card_union_of_disjoint hd, Fin.card_Iio, Fin.card_Iio] at hc
    change (σ (Fin.castAdd n i)).val = i.val + _ at hc
    omega
  have hsum : (∑ i : Fin (n+n), (if i.val < n then (σ i).val - i.val else 0)) + (∑ i : Fin n, i.val) =
      ∑ i ∈ s, i.val := by
    rw [Fin.sum_univ_add (a := n) (b := n)
      (fun i : Fin (n+n) => if i.val < n then (σ i).val - i.val else 0)]
    have hleft : (∑ i : Fin n, if (Fin.castAdd n i).val < n then (σ (Fin.castAdd n i)).val -
        (Fin.castAdd n i).val else 0) =
        ∑ i : Fin n, ((σ (Fin.castAdd n i)).val - i.val) := by
      exact Finset.sum_congr rfl (fun i _ => if_pos i.isLt)
    have hright : (∑ i : Fin n, if (Fin.natAdd n i).val < n then (σ (Fin.natAdd n i)).val -
        (Fin.natAdd n i).val else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact if_neg (by change ¬n + i.val < n; omega)
    rw [hleft, hright, add_zero]
    have hsumSub : (∑ i : Fin n, ((σ (Fin.castAdd n i)).val - i.val + i.val)) =
        ∑ i : Fin n, (σ (Fin.castAdd n i)).val :=
      Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hsmall i))
    rw [Finset.sum_add_distrib] at hsumSub
    rw [hsumSub, ← s.map_orderEmbOfFin_univ h, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _
    rw [h₀]
    rfl
  have hSign : (-1 : ℤˣ) ^ (∑ i : Fin n, i.val) = 1 := hEven.neg_one_pow
  rw [twoBlockShuffle_sign σ hmono, ← hsum, pow_add, hSign, mul_one]

#print axioms orderedMiddleShuffle_sign_of_even

end MumfordUpstream.MiddleDegreeShuffle
