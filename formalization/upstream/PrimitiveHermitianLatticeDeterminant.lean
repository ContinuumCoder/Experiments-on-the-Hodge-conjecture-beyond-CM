import Mathlib

/-! Determinants of the alternating trace form of a quadratic Hermitian
matrix, in the basis built from a purely imaginary generator. -/

namespace MumfordUpstream.PrimitiveHermitianLatticeDeterminant

open Matrix

noncomputable section

variable {F : Type*} [Field F] [CharZero F] {I : Type*} [Fintype I] [DecidableEq I]

omit [CharZero F] in
private theorem det_alternatingUnitBlocks :
    (fromBlocks 0 1 (-1) 0 : Matrix (I ⊕ I) (I ⊕ I) F).det = 1 := by
  let U : Matrix (I ⊕ I) (I ⊕ I) F := fromBlocks 1 1 0 1
  let V : Matrix (I ⊕ I) (I ⊕ I) F := fromBlocks 1 0 (-1) 1
  have h : U * V * U = fromBlocks (0 : Matrix I I F) 1 (-1) 0 := by
    simp only [U, V, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_zero, add_neg_cancel, neg_add_cancel, add_zero, zero_add]
  rw [← h, Matrix.det_mul, Matrix.det_mul]
  simp [U, V]

private theorem imaginaryBasis_determinant_ne_zero (θ : F) (hθ : θ ≠ 0) :
    (fromBlocks (1 : Matrix I I F) (θ • (1 : Matrix I I F)) 1 ((-θ) • (1 : Matrix I I F))).det ≠ 0 := by
  let P := fromBlocks (1 : Matrix I I F) (θ • (1 : Matrix I I F)) 1 ((-θ) • (1 : Matrix I I F))
  let V : Matrix (I ⊕ I) (I ⊕ I) F := fromBlocks 1 0 (-1) 1
  have h : V * P = fromBlocks (1 : Matrix I I F) (θ • (1 : Matrix I I F)) 0
      ((-(2 : F) * θ) • (1 : Matrix I I F)) := by
    simp only [V, P, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      add_zero, neg_add_cancel, Matrix.neg_mul, ← neg_smul, ← add_smul]
    congr 2
    ring
  have hV : V.det = 1 := by simp [V]
  have hDet := congrArg Matrix.det h
  rw [Matrix.det_mul, hV, one_mul, det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
    Matrix.det_smul, Matrix.det_one, mul_one] at hDet
  change P.det ≠ 0
  rw [hDet]
  exact pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hθ)

/-- The normalized alternating trace block has determinant equal to the
square of the Hermitian determinant. The quadratic generator satisfies
`θ² = −d`, and `A` and `B` are the symmetric and alternating coefficient matrices. -/
theorem det_alternatingTraceBlocks (θ d : F) (hθ : θ ≠ 0) (hd : θ * θ = -d)
    (A B : Matrix I I F) (hA : A.transpose = A) (hB : B.transpose = -B) :
    (fromBlocks (-B) A (-A) (-(d • B))).det = ((A + θ • B).det) ^ 2 := by
  let P := fromBlocks (1 : Matrix I I F) (θ • (1 : Matrix I I F)) 1 ((-θ) • (1 : Matrix I I F))
  let R := fromBlocks A (d • B) (-B) A
  let D := fromBlocks (A - θ • B) 0 0 (A + θ • B)
  let J : Matrix (I ⊕ I) (I ⊕ I) F := fromBlocks 0 1 (-1) 0
  have hJR : J * R = fromBlocks (-B) A (-A) (-(d • B)) := by
    simp [J, R, Matrix.fromBlocks_multiply]
  have hPR : P * R = D * P := by
    simp only [P, R, D, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg,
      smul_neg, neg_smul, smul_add, smul_smul, smul_zero, sub_eq_add_neg,
      neg_mul, hd, neg_neg, neg_zero, add_zero]
    refine fromBlocks_inj.mpr ⟨rfl,add_comm _ _,rfl,?_⟩
    simp [neg_add_rev]
  have hRP := congrArg Matrix.det hPR
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm P.det R.det] at hRP
  have hdet : R.det = D.det :=
    mul_right_cancel₀ (imaginaryBasis_determinant_ne_zero θ hθ) hRP
  have hbar : (A - θ • B).det = (A + θ • B).det := by
    have ht : (A + θ • B).transpose = A - θ • B := by
      simp [hA, hB, sub_eq_add_neg]
    rw [← ht, Matrix.det_transpose]
  rw [← hJR, Matrix.det_mul, show J.det = 1 from det_alternatingUnitBlocks,
    one_mul, hdet, show D.det = (A - θ • B).det * (A + θ • B).det from
      det_fromBlocks_zero₂₁ _ _ _, hbar, pow_two]

/-- Scaling from the normalized block to the alternating trace form
contributes a square to its determinant. -/
theorem det_scaledAlternatingTraceBlocks (θ d c : F) (hθ : θ ≠ 0) (hd : θ * θ = -d)
    (A B : Matrix I I F) (hA : A.transpose = A) (hB : B.transpose = -B) :
    (c • fromBlocks (-B) A (-A) (-(d • B))).det =
      (c ^ Fintype.card I * (A + θ • B).det) ^ 2 := by
  rw [Matrix.det_smul, det_alternatingTraceBlocks θ d hθ hd A B hA hB,
    Fintype.card_sum, ← Nat.mul_two, pow_mul, mul_pow]

#print axioms det_scaledAlternatingTraceBlocks

end

end MumfordUpstream.PrimitiveHermitianLatticeDeterminant
