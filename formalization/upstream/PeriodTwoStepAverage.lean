import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Module.BigOperators

/-! The primitive weights cancel the endpoint of an interval whenever
the square of the deck transformation acts trivially on that endpoint. -/

namespace MumfordUpstream

open Finset

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem twoStep_sum_smul (z : K) (v : ℕ → V) (hv : ∀ k, v (k+2) = v k) (n : ℕ) :
    (∑ k ∈ range (2*n), z^k • v k) =
      (∑ k ∈ range n, (z^2)^k) • (v 0 + z • v 1) := by
  have hv₀ (j : ℕ) : v (2*j) = v 0 := by
    induction j with
    | zero => rfl
    | succ j ih => simpa only [Nat.mul_succ, hv, ih]
  have hv₁ (j : ℕ) : v (2*j+1) = v 1 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show 2*(j+1)+1 = 2*j+1+2 by omega, hv, ih]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n+1) = 2*n+1+1 by omega, sum_range_succ, sum_range_succ,
      ih, hv₀, hv₁, pow_succ z (2*n), pow_mul z 2 n, sum_range_succ,
      add_smul, smul_add, mul_smul, add_assoc]
    rw [smul_add]

theorem twoStep_primitive_sum_eq_zero (z : K) (v : ℕ → V) (hv : ∀ k, v (k+2) = v k)
    (n : ℕ) (hz : z^2 ≠ 1) (horder : z ^ (2*n) = 1) :
    (∑ k ∈ range (2*n), z^k • v k) = 0 := by
  rw [twoStep_sum_smul z v hv n]
  have h := geom_sum_mul (z^2) n
  rw [← pow_mul, horder, sub_self] at h
  rw [(mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hz), zero_smul]

#print axioms twoStep_primitive_sum_eq_zero

end MumfordUpstream
