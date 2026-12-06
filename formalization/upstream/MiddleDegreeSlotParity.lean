import MumfordUpstream.MiddleDegreeShuffle
import Mathlib.Data.Finset.Card

/-! Parity of the real basis labels in the middle-degree Kähler calculation. -/

namespace MumfordUpstream.MiddleDegreeShuffle

set_option maxRecDepth 3000

private theorem filter_odd_parity {n : ℕ} (s : Finset (Fin n)) :
    (∑ i ∈ s, i.val) % 2 = ((s.filter fun i => i.val % 2 = 1).card) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi hs =>
    rw [Finset.sum_insert hi, Finset.filter_insert]
    by_cases h : i.val % 2 = 1
    · rw [if_pos h, Finset.card_insert_of_notMem (fun h' => hi (Finset.mem_filter.mp h').1)]
      rw [Nat.add_mod i.val, hs, h, Nat.add_comm]
      exact (Nat.add_mod ((s.filter fun i => i.val % 2 = 1).card) 1 2).symm
    · rw [if_neg h, Nat.add_mod i.val, hs, show i.val % 2 = 0 by omega, zero_add, Nat.mod_mod]

/-- The alternating sign of the sum of the selected labels counts
exactly how many of the selected real coordinates are odd. -/
theorem selectedSlotSign {n : ℕ} (s : Finset (Fin n)) :
    (-1 : ℤˣ) ^ (∑ i ∈ s, i.val) =
      (-1 : ℤˣ) ^ (s.filter fun i => i.val % 2 = 1).card := by
  have hp (k : ℕ) : (-1 : ℤˣ) ^ k = (-1 : ℤˣ) ^ (k % 2) := by
    conv_lhs => rw [← Nat.mod_add_div k 2, pow_add, pow_mul]
    simp [pow_two, Int.units_mul_self]
  rw [hp (∑ i ∈ s, i.val), hp ((s.filter fun i => i.val % 2 = 1).card), filter_odd_parity]

#print axioms selectedSlotSign

end MumfordUpstream.MiddleDegreeShuffle
