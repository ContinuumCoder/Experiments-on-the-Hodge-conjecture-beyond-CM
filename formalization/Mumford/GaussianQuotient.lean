import Mathlib.Tactic

/-!
# Invariant coordinates in Section 2.1

The four roots are the three roots on copies of the covering curve and
the fourth root on the auxiliary elliptic curve. These identities check
the proposed generators and their equation in the invariant function
field. They are identities over any field of coefficients.
-/

namespace Mumford.GaussianQuotient

open scoped BigOperators

variable {k : Type*} [Field k]

/-- The product of the four roots is unchanged by permutations. In the
manuscript only the first three factors are permuted. -/
theorem rootProduct_perm (r : Fin 4 → k) (σ : Equiv.Perm (Fin 4)) :
    (∏ j, r (σ j)) = ∏ j, r j :=
  Equiv.prod_comp σ r

/-- The rotated roots and the simultaneous elliptic automorphism leave
the two Weierstrass coordinates fixed. -/
theorem matching_rotation_fixes_coordinates (i : k) (hi : i ^ 2 = -1)
    (r : Fin 4 → k) (j : Fin 4 → ℕ) (x₀ y₀ : k) :
    let J := ∑ t, j t
    let ξ := ∏ t, r t
    let ξ' := ∏ t, i ^ j t * r t
    ξ' ^ 2 * ((-1 : k) ^ J * x₀) = ξ ^ 2 * x₀ ∧
      ξ' ^ 3 * (i ^ J * y₀) = ξ ^ 3 * y₀ := by
  dsimp only
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  let J := ∑ t, j t
  have hx : (i ^ J) ^ 2 * (-1 : k) ^ J = 1 := by
    rw [← pow_mul, Nat.mul_comm J 2, pow_mul, hi, ← mul_pow]
    simp
  have hy : (i ^ J) ^ 3 * i ^ J = 1 := by
    have hi4 : i ^ 4 = 1 := by
      rw [show i ^ 4 = (i ^ 2) ^ 2 by ring, hi]
      simp
    rw [← pow_mul, ← pow_add, show J * 3 + J = 4 * J by omega, pow_mul, hi4, one_pow]
  constructor
  · rw [mul_pow]
    calc
      _ = ((i ^ J) ^ 2 * (-1 : k) ^ J) * ((∏ t, r t) ^ 2 * x₀) := by ring
      _ = _ := by rw [hx, one_mul]
  · rw [mul_pow]
    calc
      _ = ((i ^ J) ^ 3 * i ^ J) * ((∏ t, r t) ^ 3 * y₀) := by ring
      _ = _ := by rw [hy, one_mul]

/-- The equation of the descended Weierstrass coordinates. -/
theorem descended_weierstrass_equation (r B : Fin 4 → k) (x₀ y₀ : k)
    (hr : ∀ j, r j ^ 4 = B j) (he : y₀ ^ 2 = x₀ ^ 3 + x₀) :
    let ξ := ∏ j, r j
    (ξ ^ 3 * y₀) ^ 2 = (ξ ^ 2 * x₀) ^ 3 + (∏ j, B j) * (ξ ^ 2 * x₀) := by
  let ξ := ∏ j, r j
  have hξ : ξ ^ 4 = ∏ j, B j := by
    dsimp [ξ]
    rw [← Finset.prod_pow]
    simp_rw [hr]
  change (ξ ^ 3 * y₀) ^ 2 = (ξ ^ 2 * x₀) ^ 3 + (∏ j, B j) * (ξ ^ 2 * x₀)
  rw [mul_pow, he, ← hξ]
  ring

end Mumford.GaussianQuotient
