import MumfordUpstream.CyclicPeriodIntervalProjectionNormalization
import MumfordUpstream.CyclicPeriodPrimitiveRankTransport
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! An invertible actual interval pairing matrix produces a basis of the
original rational primitive space over the deck field. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Matrix Module Mumford.Cubic Mumford.CyclicPeriodField
open scoped TensorProduct Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable (ζ : ℂ) (hζ : ζ^b.coverDegree = 1)
variable (K : Subfield ℂ) (z : K)

private abbrev P := compactPeriodRationalPrimitiveProjector b p hp ζ hζ
private abbrev V := (P b p hp ζ hζ).range
private abbrev E := PrimitiveDeckField b
private abbrev Q (a : K) := compactPeriodHomologyCharacterProjection K b p hp ζ hζ a
private abbrev h := compactPrimitiveHermitian b p hp ζ hζ

/-- Rows use the inverse character and columns the direct character,
as in the cup pairing after Poincaré duality. -/
def compactPeriodIntervalPairingMatrix (u : Fin 6 → compactPeriodRationalH1 b p hp) :
    Matrix (Fin 6) (Fin 6) K :=
  Matrix.of fun i j => (compactPeriodCurveIntersectionForm b p hp).baseChange K
    (Q b p hp ζ hζ K z⁻¹ ((1 : K) ⊗ₜ[ℚ] u i))
    (Q b p hp ζ hζ K z ((1 : K) ⊗ₜ[ℚ] u j))

/-- The individual interval entries expressed in the primitive Hermitian form. -/
theorem compactPeriodIntervalPairingMatrix_hermitian
    (hz : IsPrimitiveRoot z b.coverDegree) (u : Fin 6 → compactPeriodRationalH1 b p hp) (i j : Fin 6) :
    let σ := primitiveDeckFieldEmbedding b z hz
    compactPeriodIntervalPairingMatrix b p hp ζ hζ K z u i j =
      σ (h b p hp ζ hζ (compactPeriodPrimitiveOfHomology b p hp ζ hζ (u j))
          (compactPeriodPrimitiveOfHomology b p hp ζ hζ (u i))) /
        (2 * σ (primitiveDeckImaginary b)) := by
  unfold compactPeriodIntervalPairingMatrix
  rw [Matrix.of_apply]
  exact compactPeriodProjectedIntersection_hermitian b p hp ζ hζ K z hz (u i) (u j)

private def hermitianAt (y : V b p hp ζ hζ) :
    V b p hp ζ hζ →ₗ[E b] E b where
  toFun x := h b p hp ζ hζ x y
  map_add' x x' := compactPrimitiveHermitian_add_left b p hp ζ hζ x x' y
  map_smul' r x := compactPrimitiveHermitian_field_left b p hp ζ hζ r x y

/-- An explicit nonsingular interval matrix compares determinants in
the primitive cup space without choosing or presupposing a basis. -/
theorem exists_compactPeriodIntervalBasis_of_det_ne_zero (hgen : IsPrimitiveRoot ζ b.coverDegree)
    (hz : IsPrimitiveRoot z b.coverDegree) (u : Fin 6 → compactPeriodRationalH1 b p hp)
    (hn : (compactPeriodIntervalPairingMatrix b p hp ζ hζ K z u).det ≠ 0) :
    let σ := primitiveDeckFieldEmbedding b z hz
    ∃ e : Basis (Fin 6) (E b) (V b p hp ζ hζ),
      (∀ j, e j = compactPeriodPrimitiveOfHomology b p hp ζ hζ (u j)) ∧
      (compactPeriodIntervalPairingMatrix b p hp ζ hζ K z u).det =
        (2 * σ (primitiveDeckImaginary b))⁻¹ ^ 6 * σ (compactPrimitiveHermitianGram b p hp ζ hζ e).det := by
  dsimp only
  classical
  let M := compactPeriodIntervalPairingMatrix b p hp ζ hζ K z u
  let σ := primitiveDeckFieldEmbedding b z hz
  let a (j : Fin 6) := compactPeriodPrimitiveOfHomology b p hp ζ hζ (u j)
  let s := (2 * σ (primitiveDeckImaginary b))⁻¹
  have hM (i j : Fin 6) : M i j = s * σ (h b p hp ζ hζ (a j) (a i)) := by
    change (compactPeriodCurveIntersectionForm b p hp).baseChange K
      (Q b p hp ζ hζ K z⁻¹ ((1 : K) ⊗ₜ[ℚ] u i))
      (Q b p hp ζ hζ K z ((1 : K) ⊗ₜ[ℚ] u j)) = _
    rw [compactPeriodProjectedIntersection_hermitian b p hp ζ hζ K z hz,div_eq_mul_inv,mul_comm]
  have ha : LinearIndependent (E b) a := by
    rw [linearIndependent_iff_injective_fintypeLinearCombination,← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    intro c hc
    change Fintype.linearCombination (E b) a c = 0 at hc
    have hZero : M *ᵥ (σ ∘ c) = 0 := by
      funext i
      have hEval := congrArg (hermitianAt b p hp ζ hζ (a i)) hc
      rw [Fintype.linearCombination_apply,map_sum,map_zero] at hEval
      simp only [map_smul,smul_eq_mul] at hEval
      have hEval' := congrArg (fun t => s * σ t) hEval
      simp only [map_sum,map_mul,map_zero,mul_zero,Finset.mul_sum] at hEval'
      change (∑ j, M i j * σ (c j)) = 0
      calc
        _ = ∑ j, s * (σ (c j) * σ ((hermitianAt b p hp ζ hζ (a i)) (a j))) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hM]
          rw [mul_assoc,mul_comm (σ (h b p hp ζ hζ (a j) (a i))) (σ (c j))]
          rfl
        _ = 0 := hEval'
    have hc₀ : σ ∘ c = 0 := Matrix.mulVec_injective_of_det_ne_zero hn
      (hZero.trans (Matrix.mulVec_zero M).symm)
    funext i
    exact σ.injective ((congrFun hc₀ i).trans (map_zero σ).symm)
  have hd : Fintype.card (Fin 6) = finrank (E b) (V b p hp ζ hζ) := by
    rw [Fintype.card_fin]
    exact (compactPrimitiveDeck_finrank_six_all b p hp ζ hgen).symm
  let e := basisOfLinearIndependentOfCardEqFinrank ha hd
  have he (j : Fin 6) : e j = a j :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank ha hd) j
  refine ⟨e,he,?_⟩
  have hMatrix : M = s • (compactPrimitiveHermitianGram b p hp ζ hζ e).map σ := by
    apply Matrix.ext
    intro i j
    change M i j = s * σ (h b p hp ζ hζ (e j) (e i))
    rw [he,he,hM]
  change M.det = s^6 * σ (compactPrimitiveHermitianGram b p hp ζ hζ e).det
  rw [hMatrix,Matrix.det_smul,Fintype.card_fin]
  exact congrArg (s^6 * ·) (RingHom.map_det σ.toRingHom _).symm

/-- A determinant given by the reference interval form and a rational
scale determines the norm class of the actual primitive cup. -/
theorem exists_compactPrimitiveNorm_of_intervalDeterminant (hgen : IsPrimitiveRoot ζ b.coverDegree)
    (hz : IsPrimitiveRoot z b.coverDegree) (u : Fin 6 → compactPeriodRationalH1 b p hp)
    (c : ℚ) (hc : c ≠ 0)
    (hdet :
      let σ := primitiveDeckFieldEmbedding b z hz
      (compactPeriodIntervalPairingMatrix b p hp ζ hζ K z u).det =
        (2 * σ (primitiveDeckImaginary b))⁻¹ ^ 6 *
          σ ((algebraMap ℚ (E b) c)^6 * (primitiveIntervalHermitianMatrix b).det)) :
    ∃ e : Basis (Fin 6) (E b) (V b p hp ζ hζ),
      NegativeDeterminantIsNorm b (compactPrimitiveHermitianGram b p hp ζ hζ e) := by
  let σ := primitiveDeckFieldEmbedding b z hz
  let s := (2 * σ (primitiveDeckImaginary b))⁻¹
  let A := primitiveIntervalHermitianMatrix b
  have hθ : σ (primitiveDeckImaginary b) ^ 2 ≠ 0 := by
    have h := congrArg σ (primitiveDeckImaginary_sq b)
    simp only [map_pow,map_neg,AlgHom.commutes] at h
    rw [h,neg_ne_zero,map_ne_zero]
    cases b <;> norm_num [primitiveDeckImaginarySquare]
  have hs : s^6 ≠ 0 := pow_ne_zero _ (inv_ne_zero (mul_ne_zero two_ne_zero (fun h₀ => hθ (by simp [h₀]))))
  have hA : A.det ≠ 0 := by
    change (primitiveIntervalHermitianMatrix b).det ≠ 0
    cases b
    · rw [gaussian_primitiveIntervalHermitian_det]
      norm_num
    · rw [eisenstein_primitiveIntervalHermitian_det]
      norm_num
  change (compactPeriodIntervalPairingMatrix b p hp ζ hζ K z u).det =
    s^6 * σ ((algebraMap ℚ (E b) c)^6 * A.det) at hdet
  have hn : (compactPeriodIntervalPairingMatrix b p hp ζ hζ K z u).det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero hs ((map_ne_zero σ).mpr
      (mul_ne_zero (pow_ne_zero _ ((map_ne_zero (algebraMap ℚ (E b))).mpr hc)) hA))
  obtain ⟨e,_,he⟩ := exists_compactPeriodIntervalBasis_of_det_ne_zero b p hp ζ hζ K z hgen hz u hn
  have hEqual : (compactPrimitiveHermitianGram b p hp ζ hζ e).det =
      (algebraMap ℚ (E b) c)^6 * A.det :=
    σ.injective (mul_left_cancel₀ hs (he.symm.trans hdet))
  let T := algebraMap ℚ (E b) c • A
  have hT : T.det = (compactPrimitiveHermitianGram b p hp ζ hζ e).det := by
    rw [hEqual]
    change (algebraMap ℚ (E b) c • A).det = _
    simp only [Matrix.det_smul,Fintype.card_fin]
  obtain ⟨a,ha,hNormA⟩ := (negativeDeterminantIsNorm_rationalScale b A c hc).mp
    (primitiveIntervalHermitian_negativeDetNorm b)
  exact ⟨e,a,ha,hNormA.trans (congrArg Neg.neg hT)⟩

#print axioms exists_compactPeriodIntervalBasis_of_det_ne_zero
#print axioms exists_compactPrimitiveNorm_of_intervalDeterminant

end

end MumfordUpstream.CyclicPeriodCompactCurve
