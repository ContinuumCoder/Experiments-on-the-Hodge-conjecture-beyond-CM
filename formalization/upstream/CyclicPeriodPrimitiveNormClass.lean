import MumfordUpstream.CyclicPeriodDeckNumberField
import Mumford.CorestrictionNorm
import Mumford.TwistedPairing

/-! The interval determinants in the Gaussian and Eisenstein primitive
fields, and their norm classes under the changes used in compact duality. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Matrix Module Polynomial Mumford.CyclicPeriodField
open Mumford.TwistedPairing

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

variable (b : CoverType)

instance : Algebra.IsQuadraticExtension ℚ (PrimitiveDeckField b) where
  finrank_eq_two' := primitiveDeckField_finrank b

instance : FiniteDimensional ℚ (PrimitiveDeckField b) :=
  Module.finite_of_finrank_pos (by rw [primitiveDeckField_finrank]; decide)

abbrev primitiveDeckRoot : PrimitiveDeckField b := AdjoinRoot.root (primitiveDeckFactor b)

theorem primitiveDeckRoot_isPrimitiveRoot : IsPrimitiveRoot (primitiveDeckRoot b) b.coverDegree := by
  let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / b.coverDegree)
  have hz : IsPrimitiveRoot z b.coverDegree := Complex.isPrimitiveRoot_exp _ b.coverDegree_ne_zero
  let e := primitiveDeckFieldEmbedding b z hz
  apply (IsPrimitiveRoot.map_iff_of_injective e.injective).mp
  change IsPrimitiveRoot (e (primitiveDeckRoot b)) b.coverDegree
  simpa [e] using hz

/-- The quadratic involution exchanges the two primitive deck roots. -/
def primitiveDeckConjugation : PrimitiveDeckField b ≃ₐ[ℚ] PrimitiveDeckField b :=
  primitiveDeckFieldEquiv b (primitiveDeckRoot b)⁻¹ (primitiveDeckRoot_isPrimitiveRoot b).inv
    (primitiveDeckField_finrank b)

@[simp] theorem primitiveDeckConjugation_root :
    primitiveDeckConjugation b (primitiveDeckRoot b) = (primitiveDeckRoot b)⁻¹ := by
  exact primitiveDeckFieldEquiv_root _ _ _ _

theorem primitiveDeckConjugation_ne_one : primitiveDeckConjugation b ≠ 1 := by
  let r := primitiveDeckRoot b
  have hr := primitiveDeckRoot_isPrimitiveRoot b
  intro h
  have hh := DFunLike.congr_fun h r
  change primitiveDeckConjugation b r = r at hh
  rw [primitiveDeckConjugation_root] at hh
  have hs : r ^ 2 = 1 := calc
    r ^ 2 = r⁻¹ * r := (pow_two r).trans (congrArg (· * r) hh.symm)
    _ = 1 := inv_mul_cancel₀ (hr.ne_zero b.coverDegree_ne_zero)
  exact hr.pow_ne_one_of_pos_of_lt (by decide) (by cases b <;> decide) hs

theorem primitiveDeckEmbedding_conjugation {z : ℂ} (hz : IsPrimitiveRoot z b.coverDegree)
    (a : PrimitiveDeckField b) :
    primitiveDeckFieldEmbedding b z hz (primitiveDeckConjugation b a) =
      star (primitiveDeckFieldEmbedding b z hz a) := by
  let e := primitiveDeckFieldEmbedding b z hz
  let g := primitiveDeckConjugation b
  let c := Complex.conjAe.restrictScalars ℚ
  have hcomp : e.comp g.toAlgHom = c.toAlgHom.comp e := by
    apply AdjoinRoot.algHom_ext
    change e (g (primitiveDeckRoot b)) = c (e (primitiveDeckRoot b))
    rw [show g (primitiveDeckRoot b) = (primitiveDeckRoot b)⁻¹ from primitiveDeckConjugation_root b, map_inv₀]
    have hr : e (primitiveDeckRoot b) = z := primitiveDeckFieldEmbedding_root _ _ _
    rw [hr]
    exact Complex.inv_eq_conj (hz.norm'_eq_one b.coverDegree_ne_zero)
  exact DFunLike.congr_fun hcomp a

theorem primitiveDeck_norm (a : PrimitiveDeckField b) :
    algebraMap ℚ (PrimitiveDeckField b) (Algebra.norm ℚ a) = primitiveDeckConjugation b a * a :=
  Mumford.CorestrictionNorm.norm_eq_mul_conjugate _ (primitiveDeckConjugation_ne_one b)
    (primitiveDeckField_finrank b) a

theorem gaussian_primitiveDeckRoot_sq : primitiveDeckRoot .gaussian ^ 2 = -1 := by
  have h := AdjoinRoot.eval₂_root (primitiveDeckFactor .gaussian)
  change (X ^ 2 + 1 : ℚ[X]).eval₂ (AdjoinRoot.of _) (primitiveDeckRoot .gaussian) = 0 at h
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at h
  exact eq_neg_of_add_eq_zero_left h

theorem eisenstein_primitiveDeckRoot_sq : primitiveDeckRoot .eisenstein ^ 2 = primitiveDeckRoot .eisenstein - 1 := by
  have h := AdjoinRoot.eval₂_root (primitiveDeckFactor .eisenstein)
  change (X ^ 2 - X + 1 : ℚ[X]).eval₂ (AdjoinRoot.of _) (primitiveDeckRoot .eisenstein) = 0 at h
  simp only [eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one] at h
  linear_combination h

/-- The Hermitian interval matrix, after the change of sign and
transposition appearing in the manuscript's determinant computation. -/
def primitiveIntervalHermitianMatrix (b : CoverType) : Matrix (Fin 6) (Fin 6) (PrimitiveDeckField b) :=
  match b with
  | .gaussian =>
    let r := primitiveDeckRoot .gaussian
    (-r) • (tridiagonal (fun _ => (1 - r ^ 2) / (1 - r) ^ 2)
      (fun _ => -1 / (1 - r)) (fun _ => -r / (1 - r)) 6)ᵀ
  | .eisenstein =>
    let r := primitiveDeckRoot .eisenstein
    (-(2 * r - 1)) • (intervalMatrix (eisensteinMonodromies r) 6)ᵀ

theorem gaussian_primitiveIntervalHermitian_det :
    (primitiveIntervalHermitianMatrix .gaussian).det = -(1 / 8) := by
  simp only [primitiveIntervalHermitianMatrix, det_smul, det_transpose, Fintype.card_fin,
    gaussianMinor_eq_det _ gaussian_primitiveDeckRoot_sq]
  exact gaussian_hermitian_det _ gaussian_primitiveDeckRoot_sq

theorem eisenstein_primitiveIntervalHermitian_det :
    (primitiveIntervalHermitianMatrix .eisenstein).det = -9 := by
  set r := primitiveDeckRoot .eisenstein
  have hr : r ^ 2 = r - 1 := eisenstein_primitiveDeckRoot_sq
  have hs : (2 * r - 1) ^ 2 = -(3 : PrimitiveDeckField .eisenstein) := by linear_combination 4 * hr
  simp only [primitiveIntervalHermitianMatrix, det_smul, det_transpose, Fintype.card_fin,
    eisenstein_intervalMatrix_det _ eisenstein_primitiveDeckRoot_sq]
  exact eisenstein_hermitian_det _ hs

/-- The norm-class condition for the negative determinant of the actual
matrix, expressed inside the quadratic field. -/
def NegativeDeterminantIsNorm (A : Matrix (Fin 6) (Fin 6) (PrimitiveDeckField b)) : Prop :=
  ∃ u : PrimitiveDeckField b, u ≠ 0 ∧ algebraMap ℚ (PrimitiveDeckField b) (Algebra.norm ℚ u) = -A.det

/-- Explicit norm witnesses for the two reference interval matrices. -/
theorem primitiveIntervalHermitian_negativeDetNorm :
    NegativeDeterminantIsNorm b (primitiveIntervalHermitianMatrix b) := by
  cases b with
  | gaussian =>
    let r := primitiveDeckRoot .gaussian
    have hr : r ^ 2 = -1 := gaussian_primitiveDeckRoot_sq
    have hrInv : r⁻¹ = -r := by
      apply inv_eq_of_mul_eq_one_right
      linear_combination -hr
    let u := 1 / (2 + 2 * r)
    have hprod : (2 + 2 * r) * (2 - 2 * r) = 8 := by linear_combination -4 * hr
    have hne : 2 + 2 * r ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hprod
      exact (by norm_num : (0 : PrimitiveDeckField .gaussian) ≠ 8) hprod
    refine ⟨u, one_div_ne_zero hne, ?_⟩
    rw [primitiveDeck_norm, gaussian_primitiveIntervalHermitian_det, neg_neg]
    dsimp [u]
    simp only [map_div₀, map_one, map_add, map_mul, map_ofNat]
    rw [show primitiveDeckConjugation .gaussian r = -r from (primitiveDeckConjugation_root _).trans hrInv,
      mul_neg, ← sub_eq_add_neg, mul_comm]
    exact gaussian_norm_witness r hr
  | eisenstein =>
    refine ⟨algebraMap ℚ _ 3, by norm_num, ?_⟩
    rw [Algebra.norm_algebraMap, primitiveDeckField_finrank, eisenstein_primitiveIntervalHermitian_det]
    norm_num

private theorem negativeDeterminantIsNorm_scaled_det
    (A B : Matrix (Fin 6) (Fin 6) (PrimitiveDeckField b)) (v : PrimitiveDeckField b) (hv : v ≠ 0)
    (h : B.det = algebraMap ℚ (PrimitiveDeckField b) (Algebra.norm ℚ v) * A.det) :
    NegativeDeterminantIsNorm b A ↔ NegativeDeterminantIsNorm b B := by
  constructor
  · rintro ⟨u,hu,hn⟩
    refine ⟨v * u,mul_ne_zero hv hu,?_⟩
    rw [map_mul, map_mul, hn, h, mul_neg]
  · rintro ⟨u,hu,hn⟩
    refine ⟨v⁻¹ * u,mul_ne_zero (inv_ne_zero hv) hu,?_⟩
    rw [map_mul, map_mul, hn, h, ← mul_neg, ← mul_assoc, ← map_mul, ← map_mul,
      inv_mul_cancel₀ hv, map_one, map_one, one_mul]

theorem negativeDeterminantIsNorm_basisChange (A U : Matrix (Fin 6) (Fin 6) (PrimitiveDeckField b))
    (hU : U.det ≠ 0) :
    NegativeDeterminantIsNorm b A ↔ NegativeDeterminantIsNorm b
      (((primitiveDeckConjugation b).toRingHom.mapMatrix U)ᵀ * A * U) := by
  apply negativeDeterminantIsNorm_scaled_det b _ _ U.det hU
  rw [det_mul, det_mul, det_transpose, ← RingHom.map_det, primitiveDeck_norm]
  change primitiveDeckConjugation b U.det * A.det * U.det = _
  ring

theorem negativeDeterminantIsNorm_rationalScale (A : Matrix (Fin 6) (Fin 6) (PrimitiveDeckField b))
    (c : ℚ) (hc : c ≠ 0) :
    NegativeDeterminantIsNorm b A ↔ NegativeDeterminantIsNorm b (algebraMap ℚ (PrimitiveDeckField b) c • A) := by
  let v : PrimitiveDeckField b := algebraMap ℚ _ (c ^ 3)
  have hv : v ≠ 0 := by
    intro hz
    apply pow_ne_zero 3 hc
    exact (algebraMap ℚ (PrimitiveDeckField b)).injective (hz.trans (map_zero _).symm)
  have hNorm : Algebra.norm ℚ v = (c ^ 3) ^ 2 := by
    change Algebra.norm ℚ (algebraMap ℚ (PrimitiveDeckField b) (c ^ 3)) = _
    rw [Algebra.norm_algebraMap, primitiveDeckField_finrank]
  apply negativeDeterminantIsNorm_scaled_det b _ _ v hv
  rw [det_smul, Fintype.card_fin, hNorm, ← pow_mul, map_pow]

private theorem negativeDeterminantIsNorm_detInverse
    (A B : Matrix (Fin 6) (Fin 6) (PrimitiveDeckField b)) (h : B.det = A.det⁻¹) :
    NegativeDeterminantIsNorm b A ↔ NegativeDeterminantIsNorm b B := by
  constructor
  · rintro ⟨u,hu,hn⟩
    refine ⟨u⁻¹, inv_ne_zero hu, ?_⟩
    rw [Algebra.norm_inv, map_inv₀, hn, h]
    exact inv_neg
  · rintro ⟨u,hu,hn⟩
    refine ⟨u⁻¹, inv_ne_zero hu, ?_⟩
    rw [Algebra.norm_inv, map_inv₀, hn, h]
    calc
      (-A.det⁻¹)⁻¹ = -((A.det⁻¹)⁻¹) := inv_neg
      _ = -A.det := by rw [inv_inv]

theorem negativeDeterminantIsNorm_dual (A : Matrix (Fin 6) (Fin 6) (PrimitiveDeckField b)) :
    NegativeDeterminantIsNorm b A ↔ NegativeDeterminantIsNorm b (Aᵀ)⁻¹ := by
  apply negativeDeterminantIsNorm_detInverse b
  rw [det_nonsing_inv, det_transpose, Ring.inverse_eq_inv]

/-- The negative determinant remains a norm after duality, a nonzero
rational scaling, and any nonsingular quadratic-field basis change. -/
theorem primitiveIntervalHermitian_compact_dual_norm (c : ℚ) (hc : c ≠ 0)
    (U : Matrix (Fin 6) (Fin 6) (PrimitiveDeckField b)) (hU : U.det ≠ 0) :
    NegativeDeterminantIsNorm b (((primitiveDeckConjugation b).toRingHom.mapMatrix U)ᵀ *
      (algebraMap ℚ (PrimitiveDeckField b) c • (primitiveIntervalHermitianMatrix b)ᵀ⁻¹) * U) :=
  (negativeDeterminantIsNorm_basisChange b _ U hU).mp
    ((negativeDeterminantIsNorm_rationalScale b _ c hc).mp
      ((negativeDeterminantIsNorm_dual b _).mp (primitiveIntervalHermitian_negativeDetNorm b)))

def primitiveDeckImaginary : (b : CoverType) → PrimitiveDeckField b
  | .gaussian => primitiveDeckRoot .gaussian
  | .eisenstein => 2 * primitiveDeckRoot .eisenstein - 1

def primitiveDeckImaginarySquare : CoverType → ℚ
  | .gaussian => 1
  | .eisenstein => 3

theorem primitiveDeckImaginary_sq (b : CoverType) :
    primitiveDeckImaginary b ^ 2 = -(algebraMap ℚ (PrimitiveDeckField b) (primitiveDeckImaginarySquare b)) := by
  cases b
  · simpa [primitiveDeckImaginary, primitiveDeckImaginarySquare] using gaussian_primitiveDeckRoot_sq
  · simp only [primitiveDeckImaginary, primitiveDeckImaginarySquare, map_ofNat]
    linear_combination 4 * eisenstein_primitiveDeckRoot_sq

theorem primitiveDeckImaginary_conjugation (b : CoverType) :
    primitiveDeckConjugation b (primitiveDeckImaginary b) = -(primitiveDeckImaginary b) := by
  cases b
  · rw [primitiveDeckImaginary, primitiveDeckConjugation_root]
    apply inv_eq_of_mul_eq_one_right
    linear_combination -gaussian_primitiveDeckRoot_sq
  · simp only [primitiveDeckImaginary, map_sub, map_mul, map_ofNat, primitiveDeckConjugation_root, map_one]
    have h : (primitiveDeckRoot .eisenstein)⁻¹ = 1 - primitiveDeckRoot .eisenstein := by
      apply inv_eq_of_mul_eq_one_right
      linear_combination -eisenstein_primitiveDeckRoot_sq
    rw [h]
    ring

#print axioms primitiveDeckEmbedding_conjugation
#print axioms primitiveDeck_norm
#print axioms primitiveIntervalHermitian_negativeDetNorm
#print axioms primitiveIntervalHermitian_compact_dual_norm

end

end MumfordUpstream.CyclicPeriodCompactCurve
