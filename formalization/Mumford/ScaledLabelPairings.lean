import Mumford.BalancedInvariants

/-! # The scalar of independently normalized labelwise pairings -/

namespace Mumford.BalancedInvariants

open Mumford.Contractions Mumford.SlotInvariants

noncomputable section

variable {K : Type*} [Field K]

/-- Multiplying each standard pairing by its local inverse trace
coefficient changes each matrix by one common scalar. The two elliptic
line pairings multiply this scalar in exactly the same way. -/
theorem labelwise_pairing_with_elliptic_scalars (q : ℕ) (σ : SlotPerm (Fin 3) (Fin q))
    (c : Fin 3 → K) (a b : K) (x y : SplitWord (Fin 3) (Fin q)) :
    (a * b) ^ q * (∏ l : Fin 3, ∏ k : Fin q,
      c l * omega (standardVector (k := K) (x l k)) (standardVector (y l (σ l k)))) =
      ((a * b) * (∏ l : Fin 3, c l)) ^ q * pairingMatrix σ x y := by
  rw [pairingMatrix_eq_labelwisePairing, labelwisePairing]
  simp only [permutationPairing, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow, mul_pow, mul_assoc]

/-- None of the three inverse-trace comparisons or the two elliptic
line comparisons can annihilate the matched tensor. -/
theorem labelwise_pairing_scalar_ne_zero (q : ℕ) (c : Fin 3 → K) (a b : K)
    (hc : ∀ l, c l ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    ((a * b) * (∏ l : Fin 3, c l)) ^ q ≠ 0 :=
  pow_ne_zero _ (mul_ne_zero (mul_ne_zero ha hb) (Finset.prod_ne_zero_iff.mpr fun l _ => hc l))

#print axioms labelwise_pairing_with_elliptic_scalars

end

end Mumford.BalancedInvariants
