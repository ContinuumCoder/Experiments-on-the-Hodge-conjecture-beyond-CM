import MumfordUpstream.CyclicPeriodPrimitiveNormClass
import MumfordUpstream.PrimitiveHermitianBinary

/-! Determinant norms for the direct difference of the actual rank-six
Hermitian Gram matrices. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Matrix Mumford.Cubic Mumford.CyclicPeriodField
open scoped Matrix

noncomputable section

variable (b : CoverType)

private abbrev K := PrimitiveDeckField b

/-- The two negative determinant norms multiply to the determinant norm
of the direct difference, including the rational rescaling of one form. -/
theorem primitiveHermitian_difference_det_norm
    (A B : Matrix (Fin 6) (Fin 6) (K b)) (hA : NegativeDeterminantIsNorm b A)
    (hB : NegativeDeterminantIsNorm b B) (c : ℚ) (hc : c ≠ 0) :
    let C := Matrix.fromBlocks ((algebraMap ℚ (K b) c) • A) 0 0 (-B)
    ∃ u : K b, u ≠ 0 ∧ algebraMap ℚ (K b) (Algebra.norm ℚ u) = C.det := by
  intro C
  obtain ⟨u,hu,hAu⟩ := hA
  obtain ⟨v,hv,hBv⟩ := hB
  let a := algebraMap ℚ (K b) c
  have ha : a ≠ 0 := (map_ne_zero (algebraMap ℚ (K b))).mpr hc
  have hCa : star a = a := (primitiveDeckConjugation b).commutes c
  have hNorm : algebraMap ℚ (K b) (Algebra.norm ℚ (a^3)) = a^6 := by
    rw [primitiveDeck_norm_eq_star_mul,star_pow,hCa,← pow_add]
  have hDet : C.det = a^6 * A.det * B.det := by
    unfold C
    rw [Matrix.det_fromBlocks_zero₁₂,Matrix.det_smul,Matrix.det_neg,Fintype.card_fin]
    ring
  refine ⟨a^3*u*v,mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha) hu) hv,?_⟩
  simp only [map_mul,hNorm,hAu,hBv,hDet]
  ring

/-- A complex congruence gives a normalized split basis for the
complexified difference. -/
theorem complexHermitian_difference_is_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B P : Matrix ι ι ℂ) (hA : A.IsHermitian) (hAd : A.det ≠ 0) (hP : Pᴴ*B*P = A) :
    ∃ T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ, T.det ≠ 0 ∧
      Tᴴ * Matrix.fromBlocks A 0 0 (-B) * T = Matrix.fromBlocks 0 1 1 0 := by
  let C : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := Matrix.fromBlocks A 0 0 (-B)
  let Q : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := Matrix.fromBlocks 1 1 P (-P)
  let R : Matrix ι ι ℂ := (2 : ℂ)⁻¹ • A⁻¹
  let S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := Matrix.fromBlocks 1 0 0 R
  let J : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := Matrix.fromBlocks 0 1 1 0
  have hQ : Qᴴ * C * Q = Matrix.fromBlocks 0 (A+A) (A+A) 0 := by
    unfold Q C
    rw [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_one,Matrix.conjTranspose_neg,one_mul,mul_zero,zero_mul,
      add_zero,zero_add,mul_neg,neg_mul,neg_neg,mul_one,hP,sub_eq_add_neg,add_neg_cancel,neg_add_cancel]
  have hR : R.IsHermitian := hA.inv.smul (by
    change star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹
    simp only [star_inv₀,star_ofNat])
  have h2A : A+A = (2 : ℂ) • A := (two_smul _ _).symm
  have hRS : (A+A)*R = 1 := by
    rw [h2A]
    unfold R
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hAd),
      smul_smul,mul_inv_cancel₀ two_ne_zero,one_smul]
  have hSR : Rᴴ*(A+A) = 1 := by
    have h := congrArg Matrix.conjTranspose hRS
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_add,hA.eq,Matrix.conjTranspose_one] at h
    exact h
  have hS : Sᴴ * Matrix.fromBlocks 0 (A+A) (A+A) 0 * S = J := by
    unfold S J
    rw [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_one,Matrix.conjTranspose_zero,one_mul,mul_zero,zero_mul,
      add_zero,zero_add,mul_one,hRS,hSR]
  let T := Q*S
  have hT : Tᴴ*C*T = J := by
    calc
      _ = Sᴴ*(Qᴴ*C*Q)*S := by simp [T,Matrix.conjTranspose_mul,mul_assoc]
      _ = _ := by rw [hQ,hS]
  have hJ : J*J = 1 := by
    unfold J
    rw [Matrix.fromBlocks_multiply]
    simp only [zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,Matrix.fromBlocks_one]
  have hJd : J.det ≠ 0 := by
    intro he
    have h := congrArg Matrix.det hJ
    rw [Matrix.det_mul,he,zero_mul,Matrix.det_one] at h
    exact zero_ne_one h
  have hTd : T.det ≠ 0 := by
    intro he
    have h := congrArg Matrix.det hT
    rw [Matrix.det_mul,he,mul_zero] at h
    exact hJd h.symm
  exact ⟨T,hTd,hT⟩

#print axioms primitiveHermitian_difference_det_norm
#print axioms complexHermitian_difference_is_split

end

end MumfordUpstream.CyclicPeriodCompactCurve
