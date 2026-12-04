import Mathlib.Tactic

/-!
# Determinants of the twisted pairings in Sections 2.5 and 2.6

The interval intersection matrices come from the geometry in the manuscript.
These theorems check the determinant expansion and the two specializations.
-/

set_option autoImplicit false

namespace Mumford.TwistedPairing

section Matrix

variable {R : Type*} [CommRing R]

/-- A tridiagonal matrix with the off-diagonal entries indexed by their
upper-left diagonal positions. -/
def tridiagonal (d u l : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if (i : ℕ) = (j : ℕ) then d i
    else if (j : ℕ) = (i : ℕ) + 1 then u i
    else if (i : ℕ) = (j : ℕ) + 1 then l j
    else 0

/-- Expanding along the first row, and then the first column of its second
minor, gives the continuant recurrence for the full tridiagonal determinant. -/
theorem det_tridiagonal (d u l : ℕ → R) (n : ℕ) :
    (tridiagonal d u l (n + 2)).det =
      d 0 * (tridiagonal (fun j => d (j + 1)) (fun j => u (j + 1))
        (fun j => l (j + 1)) (n + 1)).det -
      u 0 * l 0 * (tridiagonal (fun j => d (j + 2)) (fun j => u (j + 2))
        (fun j => l (j + 2)) n).det := by
  let M := tridiagonal d u l (n + 2)
  let N := M.submatrix Fin.succ (1 : Fin (n + 2)).succAbove
  have h00 : M 0 0 = d 0 := by simp [M, tridiagonal]
  have h01 : M 0 1 = u 0 := by simp [M, tridiagonal]
  have h0j (j : Fin n) : M 0 j.succ.succ = 0 := by simp [M, tridiagonal]
  have hminor0 : M.submatrix Fin.succ Fin.succ =
      tridiagonal (fun j => d (j + 1)) (fun j => u (j + 1)) (fun j => l (j + 1)) (n + 1) := by
    apply Matrix.ext
    intro i j
    simp [M, tridiagonal]
  have hN00 : N 0 0 = l 0 := by simp [N, M, tridiagonal]
  have hNj0 (j : Fin n) : N j.succ 0 = 0 := by
    simp [N, M, tridiagonal]
  have hminorN : N.submatrix Fin.succ Fin.succ =
      tridiagonal (fun j => d (j + 2)) (fun j => u (j + 2)) (fun j => l (j + 2)) n := by
    apply Matrix.ext
    intro i j
    simp [N, M, tridiagonal]
  have hN : N.det = l 0 * (tridiagonal (fun j => d (j + 2))
      (fun j => u (j + 2)) (fun j => l (j + 2)) n).det := by
    rw [Matrix.det_succ_column_zero N, Fin.sum_univ_succ]
    simp [hN00, hNj0, hminorN]
  change M.det = _
  rw [Matrix.det_succ_row_zero M, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [h00, h01, h0j, hminor0, ← show N = M.submatrix Fin.succ (1 : Fin (n + 2)).succAbove by rfl,
    hN, ← mul_assoc, sub_eq_add_neg]

end Matrix

variable {k : Type*} [Field k] [CharZero k]

theorem gaussian_entries (i : k) (hi : i ^ 2 = -1) :
    (1 - i ^ 2) / (1 - i) ^ 2 = i ∧ i / (1 - i) ^ 2 = -(1 / 2) := by
  have hn : 1 - i ≠ 0 := by
    intro he
    have he' : i = 1 := (sub_eq_zero.mp he).symm
    rw [he'] at hi
    norm_num at hi
  constructor
  · apply (div_eq_iff (pow_ne_zero 2 hn)).2
    linear_combination (1 - i) * hi
  · apply (div_eq_iff (pow_ne_zero 2 hn)).2
    linear_combination (1 / 2 : k) * hi

def gaussianMinor (i : k) : ℕ → k
  | 0 => 1
  | 1 => i
  | n + 2 => i * gaussianMinor i (n + 1) + gaussianMinor i n / 2

theorem gaussian_sixth_minor (i : k) (hi : i ^ 2 = -1) :
    gaussianMinor i 6 = 1 / 8 := by
  have hzero : gaussianMinor i 3 = 0 := by
    simp only [gaussianMinor]
    linear_combination i * hi
  have hfour : gaussianMinor i 4 = -(1 / 4) := by
    change i * gaussianMinor i 3 + (i * i + 1 / 2) / 2 = -(1 / 4)
    rw [hzero]
    linear_combination (1 / 2 : k) * hi
  have hfive : gaussianMinor i 5 = -i / 4 := by
    change i * gaussianMinor i 4 + gaussianMinor i 3 / 2 = -i / 4
    rw [hfour, hzero]
    ring
  change i * gaussianMinor i 5 + gaussianMinor i 4 / 2 = 1 / 8
  rw [hfive, hfour]
  linear_combination -(1 / 4 : k) * hi

theorem gaussian_hermitian_det (i : k) (hi : i ^ 2 = -1) :
    (-i) ^ 6 * gaussianMinor i 6 = -(1 / 8) := by
  rw [gaussian_sixth_minor i hi, show (-i) ^ 6 = (i ^ 2) ^ 3 by ring, hi]
  norm_num

/-- The recurrence computes the determinant of the actual Gaussian matrix
with the diagonal and two adjacent entries printed in §2.5. -/
theorem gaussianMinor_eq_det (i : k) (hi : i ^ 2 = -1) (n : ℕ) :
    (tridiagonal (fun _ => (1 - i ^ 2) / (1 - i) ^ 2)
      (fun _ => -1 / (1 - i)) (fun _ => -i / (1 - i)) n).det = gaussianMinor i n := by
  obtain ⟨hdiag, hprod⟩ := gaussian_entries i hi
  have hoff : (-1 / (1 - i)) * (-i / (1 - i)) = -(1 / 2) := by
    rw [div_mul_div_comm, ← pow_two, neg_mul_neg, one_mul, hprod]
  induction n using Nat.twoStepInduction with
  | zero => simp [gaussianMinor]
  | one => simp [tridiagonal, gaussianMinor, hdiag]
  | more n ih₀ ih₁ =>
    rw [det_tridiagonal, ih₀, ih₁, hdiag, hoff, gaussianMinor]
    ring

omit [CharZero k] in
theorem gaussian_norm_witness (i : k) (hi : i ^ 2 = -1) :
    (1 / (2 + 2 * i)) * (1 / (2 - 2 * i)) = (1 / 8 : k) := by
  have hp : (2 + 2 * i) * (2 - 2 * i) = 8 := by
    linear_combination -4 * hi
  rw [div_mul_div_comm, hp, one_mul]

omit [CharZero k] in
theorem eisenstein_recurrence_step (a b B P : k)
    (ha : 1 - a ≠ 0) (hb : 1 - b ≠ 0) (hP : P ≠ 0) :
    (1 - a * b) / ((1 - a) * (1 - b)) * ((1 - B * a) / ((1 - a) * P)) -
        a / (1 - a) ^ 2 * ((1 - B) / P) =
      (1 - B * a * b) / ((1 - a) * (1 - b) * P) := by
  field_simp
  ring

/-- The matrix on consecutive intervals with successive local monodromies
`α 0`, `α 1`, and so on. -/
def intervalMatrix (α : ℕ → k) (n : ℕ) : Matrix (Fin n) (Fin n) k :=
  tridiagonal (fun j => (1 - α j * α (j + 1)) / ((1 - α j) * (1 - α (j + 1))))
    (fun j => -1 / (1 - α (j + 1))) (fun j => -α (j + 1) / (1 - α (j + 1))) n

omit [CharZero k] in
/-- The determinant of the interval matrix, by the recurrence in §2.6.
Expanding from the first interval only reverses the order of the products. -/
theorem det_intervalMatrix (α : ℕ → k) (hα : ∀ j, 1 - α j ≠ 0) (n : ℕ) :
    (intervalMatrix α n).det =
      (1 - ∏ j ∈ Finset.range (n + 1), α j) / (∏ j ∈ Finset.range (n + 1), (1 - α j)) := by
  induction n using Nat.twoStepInduction generalizing α with
  | zero => simp [intervalMatrix, hα]
  | one => simp [intervalMatrix, tridiagonal, Finset.prod_range_succ]
  | more n ih₀ ih₁ =>
    let B := ∏ j ∈ Finset.range (n + 1), α (j + 2)
    let P := ∏ j ∈ Finset.range (n + 1), (1 - α (j + 2))
    have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hα (j + 2)
    have hB₁ : (∏ j ∈ Finset.range (n + 2), α (j + 1)) = B * α 1 := by
      rw [Finset.prod_range_succ']
    have hP₁ : (∏ j ∈ Finset.range (n + 2), (1 - α (j + 1))) = P * (1 - α 1) := by
      rw [Finset.prod_range_succ']
    have hB₀ : (∏ j ∈ Finset.range (n + 3), α j) = B * α 1 * α 0 := by
      rw [Finset.prod_range_succ', hB₁]
    have hP₀ : (∏ j ∈ Finset.range (n + 3), (1 - α j)) = P * (1 - α 1) * (1 - α 0) := by
      rw [Finset.prod_range_succ', hP₁]
    have hoff : (-1 / (1 - α 1)) * (-α 1 / (1 - α 1)) = α 1 / (1 - α 1) ^ 2 := by
      rw [div_mul_div_comm, neg_mul_neg, one_mul, pow_two]
    unfold intervalMatrix
    rw [det_tridiagonal]
    change (1 - α 0 * α 1) / ((1 - α 0) * (1 - α 1)) *
        (intervalMatrix (fun j => α (j + 1)) (n + 1)).det -
        (-1 / (1 - α 1)) * (-α 1 / (1 - α 1)) * (intervalMatrix (fun j => α (j + 2)) n).det = _
    rw [hoff, ih₁ (fun j => α (j + 1)) (fun j => hα (j + 1)),
      ih₀ (fun j => α (j + 2)) (fun j => hα (j + 2)), hB₁, hP₁, hB₀, hP₀]
    convert eisenstein_recurrence_step (α 1) (α 0) B P (hα 1) (hα 0) hP using 1 <;> ac_rfl

theorem eisenstein_sixth_minor (z : k) (hz : z ^ 2 = z - 1) :
    (1 - z⁻¹ ^ 2) / ((1 - z) ^ 4 * (1 - z ^ 2) ^ 3) = 1 / 3 := by
  have hthird : z ^ 3 = -1 := by
    linear_combination (z + 1) * hz
  have hzInv : z⁻¹ ^ 2 = -z := by
    have hprod : z ^ 2 * -z = 1 := by
      linear_combination -hthird
    rw [inv_pow, inv_eq_of_mul_eq_one_right hprod]
  have hplus : 1 + z ≠ 0 := by
    intro he
    have he' : z = -1 := by linear_combination he
    rw [he'] at hz
    norm_num at hz
  have hd : (1 - z) ^ 4 * (1 - z ^ 2) ^ 3 = 3 * (1 + z) := by
    rw [show 1 - z = -z ^ 2 by rw [hz]; ring,
      show 1 - z ^ 2 = 2 - z by rw [hz]; ring]
    have hz8 : (-z ^ 2) ^ 4 = z ^ 2 := by
      rw [show (-z ^ 2) ^ 4 = (z ^ 3) ^ 2 * z ^ 2 by ring, hthird]
      ring
    rw [hz8]
    linear_combination (-z ^ 3 + 5 * z ^ 2 - 6 * z - 3) * hz
  rw [hzInv, hd, sub_neg_eq_add]
  field_simp

theorem eisenstein_hermitian_det (s : k) (hs : s ^ 2 = -3) :
    (-s) ^ 6 * (1 / 3) = -9 := by
  rw [show (-s) ^ 6 = (s ^ 2) ^ 3 by ring, hs]
  norm_num

/-- The seven finite monodromies remaining after the last double branch point
has been moved to infinity. -/
def eisensteinMonodromies (z : k) (j : ℕ) : k :=
  if j < 4 then z else z ^ 2

theorem eisenstein_intervalMatrix_det (z : k) (hz : z ^ 2 = z - 1) :
    (intervalMatrix (eisensteinMonodromies z) 6).det = 1 / 3 := by
  have hz₁ : 1 - z ≠ 0 := by
    intro h
    have he : z = 1 := (sub_eq_zero.mp h).symm
    rw [he] at hz
    norm_num at hz
  have hz₂ : 1 - z ^ 2 ≠ 0 := by
    intro h
    have he : z = 2 := by linear_combination -h - hz
    rw [he] at hz
    norm_num at hz
  have hα (j : ℕ) : 1 - eisensteinMonodromies z j ≠ 0 := by
    unfold eisensteinMonodromies
    split <;> assumption
  have hthird : z ^ 3 = -1 := by linear_combination (z + 1) * hz
  have hpow : z ^ 4 * (z ^ 2) ^ 3 = z⁻¹ ^ 2 := by
    have hprod : z ^ 2 * -z = 1 := by linear_combination -hthird
    rw [inv_pow, inv_eq_of_mul_eq_one_right hprod,
      show z ^ 4 * (z ^ 2) ^ 3 = (z ^ 3) ^ 3 * z by ring, hthird]
    ring
  rw [det_intervalMatrix _ hα]
  have hnum : (∏ j ∈ Finset.range 7, eisensteinMonodromies z j) = z ^ 4 * (z ^ 2) ^ 3 := by
    norm_num [Finset.prod_range_succ, eisensteinMonodromies]
    ring
  have hden : (∏ j ∈ Finset.range 7, (1 - eisensteinMonodromies z j)) =
      (1 - z) ^ 4 * (1 - z ^ 2) ^ 3 := by
    norm_num [Finset.prod_range_succ, eisensteinMonodromies]
    ring
  rw [hnum, hden, hpow, eisenstein_sixth_minor z hz]

end Mumford.TwistedPairing
