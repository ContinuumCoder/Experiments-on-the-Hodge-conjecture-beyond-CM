import MumfordUpstream.BranchRayIntersection

/-! Character weights on the separate discs over a repeated branch value. -/

namespace MumfordUpstream.BranchRayIntersection

open Finset

variable {K : Type*} [Field K] [CharZero K]

/-- The common coset phase cancels between opposite deck characters.
Here e is the number of branch discs and m is their ramification index.
The resulting local average has the same global degree factor for
simple branch values and double branch values. -/
theorem normalized_stabilizer_pairing (z : K) (hz : z ≠ 0) {e m : ℕ}
    (he : e ≠ 0) (hm : m ≠ 0) (I : ℕ → ℕ → K) :
    (∑ j ∈ range e, ∑ k ∈ range m, ∑ l ∈ range m,
      z^(j + e*k) * (z⁻¹)^(j + e*l) * I k l) / (((e*m : ℕ) : K)^2) =
      ((e*m : ℕ) : K)⁻¹ *
        ((∑ k ∈ range m, ∑ l ∈ range m, (z^e)^k * ((z^e)⁻¹)^l * I k l) / (m : K)) := by
  have hterm (j k l : ℕ) :
      z^(j + e*k) * (z⁻¹)^(j + e*l) =
        (z^e)^k * ((z^e)⁻¹)^l := by
    rw [pow_add,pow_add,pow_mul,pow_mul,inv_pow z e]
    calc
      _ = (z^j * (z⁻¹)^j) * ((z^e)^k * ((z^e)⁻¹)^l) := by ring
      _ = _ := by rw [← mul_pow z z⁻¹ j, mul_inv_cancel₀ hz, one_pow, one_mul]
  simp only [hterm, sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]
  have heK : (e : K) ≠ 0 := Nat.cast_ne_zero.mpr he
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm
  field_simp

/-- The circular-arc coefficient normalized in the positive rotation
convention is independent of which individual sheet names the disc.
The residual phase cancels in opposite entries of the local matrix. -/
theorem opposite_phase_product (z : K) (hz : z ≠ 0) (j : ℕ) (a b : K) :
    (z^j * a) * ((z⁻¹)^j * b) = a*b := by
  calc
    _ = (z^j * (z⁻¹)^j) * (a*b) := by ring
    _ = _ := by rw [← mul_pow, mul_inv_cancel₀ hz, one_pow, one_mul]

/-- For two alternating ray families, the two choices of angular
offset select the arc leaving the indexed ray or its predecessor.
The averages include the exact coefficients of the circular
replacement. -/
theorem oppositeArc_weight_averages {A : Type*} [Fintype A] [Nonempty A]
    (next : Equiv.Perm A) (a : K) (ha : a ≠ 0) (h₁ : a ≠ 1)
    (w v : A → K) (hInv : ∀ i, w i * v i = 1)
    (hStep : ∀ i, v (next i) = a⁻¹ * v i) :
    let β := fun i => a⁻¹ / (1 - a⁻¹) * v i
    ((∑ i, w i * β i) / (Fintype.card A : K) = -1 / (1 - a)) ∧
      ((∑ i, w i * β (next.symm i)) / (Fintype.card A : K) = -a / (1 - a)) := by
  classical
  let c := a⁻¹ / (1 - a⁻¹)
  have hn : (Fintype.card A : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hDen : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h₁)
  have hDenInv : 1 - a⁻¹ ≠ 0 := by
    intro h
    exact h₁ (inv_eq_one.mp (sub_eq_zero.mp h).symm)
  have hC : c = -1 / (1 - a) := by dsimp only [c]; field_simp; ring
  have hPrev (i : A) : v (next.symm i) = a * v i := by
    have h := hStep (next.symm i)
    rw [next.apply_symm_apply] at h
    rw [h,mul_inv_cancel_left₀ ha]
  have hF (i : A) : w i * (c * v i) = c := by
    rw [mul_left_comm,hInv,mul_one]
  have hP (i : A) : w i * (c * v (next.symm i)) = c*a := by
    rw [hPrev, ← mul_assoc c a,mul_left_comm,hInv,mul_one]
  change ((∑ i, w i * (c * v i)) / _ = _) ∧
    ((∑ i, w i * (c * v (next.symm i))) / _ = _)
  constructor
  · simp only [hF,sum_const,card_univ,nsmul_eq_mul]
    rw [mul_comm,mul_div_cancel_right₀ _ hn,hC]
  · simp only [hP,sum_const,card_univ,nsmul_eq_mul]
    rw [mul_comm,mul_div_cancel_right₀ _ hn,hC]
    field_simp

omit [CharZero K] in
/-- A push off of both ends of the same interval selects opposite
offset conventions at its two ends. This gives its diagonal
coefficient directly. -/
theorem twoOppositeOffsetEndpointCoefficients (a b : K) (ha : 1-a ≠ 0) (hb : 1-b ≠ 0) :
    1 / (1-a) + b / (1-b) = (1-a*b) / ((1-a)*(1-b)) := by
  field_simp
  ring

#print axioms normalized_stabilizer_pairing
#print axioms opposite_phase_product
#print axioms oppositeArc_weight_averages

end MumfordUpstream.BranchRayIntersection
