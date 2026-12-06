import MumfordUpstream.IntervalDeterminantComparison

/-! The determinant of the banded Eisenstein intersection matrix is
fixed by its diagonal and neighboring products. -/

namespace Mumford.TwistedPairing

open Matrix

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

def eisensteinIntervalDiagonal (z : K) (i : ℕ) : K :=
  if i+1 < 4 then 2*z-1 else if i < 4 then (2*z-1)*2/3 else (2*z-1)/3

def eisensteinIntervalAdjacentProduct (i : ℕ) : K :=
  if i+1 < 4 then -1 else -(1/3)

private theorem eisenstein_polynomial_relations (z : K) (hz : z^2-z+1=0) :
    (1-z)^2 = -z ∧ (1-z^2)^2 = -3*z^2 ∧ (1-z)*(1-z^2) = -(2*z-1) ∧
      z^3 = -1 ∧ z^4 = -z ∧ (2*z-1)^2 = -3 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linear_combination hz
  · linear_combination (z^2+z+1)*hz
  · linear_combination z*hz
  · linear_combination (z+1)*hz
  · linear_combination (z^2+z)*hz
  · linear_combination 4*hz

private theorem eisenstein_interval_entries (z : K) (hz : z^2-z+1=0) :
    (1-z*z)/((1-z)*(1-z)) = 2*z-1 ∧
      (1-z*z^2)/((1-z)*(1-z^2)) = (2*z-1)*2/3 ∧
      (1-z^2*z^2)/((1-z^2)*(1-z^2)) = (2*z-1)/3 ∧
      (-1/(1-z))*(-z/(1-z)) = -1 ∧
      (-1/(1-z^2))*(-z^2/(1-z^2)) = -(1/3) := by
  obtain ⟨hA,hB,hC,h3,h4,hQ⟩ := eisenstein_polynomial_relations z hz
  have hZ₀ : z ≠ 0 := by intro h; simp [h] at hz
  have hZ₁ : 1-z ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide)] at hA
    exact (neg_ne_zero.mpr hZ₀) hA.symm
  have hZ₂ : 1-z^2 ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide)] at hB
    exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 hZ₀)) hB.symm
  have hD := (mul_ne_zero hZ₁ hZ₂)
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [← pow_two (1-z),hA]
    apply (div_eq_iff (neg_ne_zero.mpr hZ₀)).mpr
    linear_combination hz
  · rw [← pow_succ',h3,hC]
    apply (div_eq_iff (hC ▸ hD)).mpr
    linear_combination ((2:K)/3)*hQ
  · rw [← pow_two (1-z^2),hB,← pow_add,show (2:ℕ)+2 = 4 by decide,h4]
    apply (div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hZ₀))).mpr
    linear_combination (2*z+1)*hz
  · rw [div_mul_div_comm,← pow_two (1-z),hA]
    apply (div_eq_iff (neg_ne_zero.mpr hZ₀)).mpr
    ring
  · rw [div_mul_div_comm,← pow_two (1-z^2),hB]
    apply (div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hZ₀))).mpr
    ring

theorem eisensteinDet_from_entries (z c : K) (hz : z^2-z+1=0) (hc : c ≠ 0)
    (M : Matrix (Fin 6) (Fin 6) K)
    (hdiag : ∀ i : Fin 6, M i i = c*eisensteinIntervalDiagonal z i.val)
    (hnear : ∀ i j : Fin 6, j.val = i.val+1 → M i j*M j i = c^2*eisensteinIntervalAdjacentProduct i.val)
    (hfar : ∀ i j : Fin 6, i.val+1 < j.val ∨ j.val+1 < i.val → M i j = 0) :
    M.det = c^6/3 := by
  let N := c⁻¹ • M
  let α := eisensteinMonodromies z
  obtain ⟨hAA,hAB,hBB,hA,hB⟩ := eisenstein_interval_entries z hz
  have hd (i : Fin 6) : N i i = (1-α i.val*α (i.val+1))/((1-α i.val)*(1-α (i.val+1))) := by
    change c⁻¹*M i i = _
    rw [hdiag,inv_mul_cancel_left₀ hc]
    fin_cases i <;> norm_num [eisensteinIntervalDiagonal,α,eisensteinMonodromies,hAA,hAB,hBB]
  have hn (i j : Fin 6) (hij : j.val = i.val+1) :
      N i j*N j i = (-1/(1-α (i.val+1)))*(-α (i.val+1)/(1-α (i.val+1))) := by
    have h : (-1/(1-α (i.val+1)))*(-α (i.val+1)/(1-α (i.val+1))) =
        eisensteinIntervalAdjacentProduct i.val := by
      by_cases h : i.val+1 < 4 <;> simp [eisensteinIntervalAdjacentProduct,α,eisensteinMonodromies,h,hA,hB]
    change c⁻¹*M i j*(c⁻¹*M j i) = _
    calc
      _ = (c⁻¹)^2*(M i j*M j i) := by ring
      _ = _ := by rw [hnear i j hij,h]; field_simp
  have hf (i j : Fin 6) (hij : i.val+1 < j.val ∨ j.val+1 < i.val) : N i j = 0 := by
    change c⁻¹*M i j = 0
    rw [hfar i j hij,mul_zero]
  have hDet : N.det = (1/3 : K) :=
    (det_eq_of_banded_entries N _ _ _ hd hn hf).trans
      (eisenstein_intervalMatrix_det z (by linear_combination hz))
  have hM : c • N = M := smul_inv_smul₀ hc M
  rw [← hM,Matrix.det_smul,Fintype.card_fin]
  change c^6*N.det = _
  rw [hDet]
  ring

#print axioms eisensteinDet_from_entries

end

end Mumford.TwistedPairing
