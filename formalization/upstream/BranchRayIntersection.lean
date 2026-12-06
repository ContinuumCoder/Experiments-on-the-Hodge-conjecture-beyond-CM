import Mumford.TwistedPairing

/-! The finite character sums for ordered rays in a ramified disk.
When two intervals meet at a branch point, the two families of
rays alternate in the cyclic order in the uniformizer. -/

namespace MumfordUpstream.BranchRayIntersection

open Finset

variable {K : Type*} [Field K] [CharZero K]

/-- Sum over ordered pairs of rays with an endpoint included. For a
fixed separation `j`, the character weight is `a ^ j`. -/
def inclusiveRaySum (a : K) (n : ℕ) : K :=
  ∑ k ∈ range n, ∑ j ∈ range (k + 1), a ^ j

private theorem prefixGeom (a : K) (n : ℕ) :
    (∑ j ∈ range n, a ^ j) * (1 - a) = 1 - a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_mul, ih, pow_succ]
    ring

theorem inclusiveRaySum_eq (a : K) (n : ℕ) (ha : a ≠ 1) (hord : a ^ n = 1) :
    inclusiveRaySum a n = (n : K) / (1 - a) := by
  have hDen : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  have hz : (∑ j ∈ range n, a ^ j) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right hDen
    rw [prefixGeom, hord, sub_self]
  apply (eq_div_iff hDen).mpr
  calc
    inclusiveRaySum a n * (1 - a) = ∑ k ∈ range n, (1 - a ^ (k + 1)) := by
      rw [inclusiveRaySum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => prefixGeom a (k + 1)
    _ = (n : K) - a * (∑ k ∈ range n, a ^ k) := by
      rw [sum_sub_distrib]
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one, pow_succ', ← Finset.mul_sum]
    _ = (n : K) := by rw [hz, mul_zero, sub_zero]

/-- The normalized skew pairing at one endpoint of the same interval.
The coincident rays cancel when taking the antisymmetric part. -/
def sameIntervalContribution (a : K) (n : ℕ) : K :=
  (inclusiveRaySum a n - inclusiveRaySum a⁻¹ n) / (2 * (n : K))

/-- The contribution of consecutive intervals with alternating rays.
Their outward orientations have opposite signs at the shared endpoint. -/
def consecutiveIntervalContribution (a : K) (n : ℕ) : K :=
  -inclusiveRaySum a n / (n : K)

omit [CharZero K] in
private theorem inv_ne_one_of_ne_one {a : K} (h : a ≠ 1) : a⁻¹ ≠ 1 := by
  intro he
  apply h
  simpa only [inv_inv, inv_one] using congrArg Inv.inv he

/-- These are the two local coefficients entering the manuscript's
interval matrix. The order of the rays fixes the off-diagonal sign. -/
theorem intervalEndpointCoefficients (a : K) (n : ℕ) (hn : n ≠ 0) (ha : a ≠ 1)
    (hord : a ^ n = 1) :
    sameIntervalContribution a n = (1 + a) / (2 * (1 - a)) ∧
      consecutiveIntervalContribution a n = -1 / (1 - a) := by
  have hN : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hA : a ≠ 0 := by
    intro he
    simp [he, hn] at hord
  have hDen : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  have hDenInv : 1 - a⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm (inv_ne_one_of_ne_one ha))
  have hInv : a⁻¹ ^ n = 1 := by rw [inv_pow, hord, inv_one]
  have hAux : (1 - a⁻¹)⁻¹ = -a / (1 - a) := by
    field_simp
    ring
  constructor
  · rw [sameIntervalContribution, inclusiveRaySum_eq a n ha hord,
      inclusiveRaySum_eq _ _ (inv_ne_one_of_ne_one ha) hInv, div_eq_mul_inv (n : K) (1 - a⁻¹), hAux]
    field_simp
    ring
  · rw [consecutiveIntervalContribution, inclusiveRaySum_eq a n ha hord]
    field_simp

/-- Summing the two diagonal endpoint contributions gives the
diagonal entry of the interval matrix. -/
theorem twoIntervalEndpoints (a b : K) (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0)
    (ha : a ≠ 1) (hb : b ≠ 1) (hA : a ^ m = 1) (hB : b ^ n = 1) :
    sameIntervalContribution a m + sameIntervalContribution b n =
      (1 - a * b) / ((1 - a) * (1 - b)) := by
  rw [(intervalEndpointCoefficients a m hm ha hA).1, (intervalEndpointCoefficients b n hn hb hB).1]
  have hDenA : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  have hDenB : 1 - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
  field_simp
  ring

#print axioms intervalEndpointCoefficients
#print axioms twoIntervalEndpoints

end MumfordUpstream.BranchRayIntersection
