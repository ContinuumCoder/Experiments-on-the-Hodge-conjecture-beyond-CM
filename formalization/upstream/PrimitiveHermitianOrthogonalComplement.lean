import MumfordUpstream.PrimitiveHermitianHyperbolicPlane
import MumfordUpstream.PrimitiveHermitianBinary
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Split an actual rational hyperbolic plane and keep its nonsingular
orthogonal complement in matrix coordinates. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Matrix Module Mumford.Cubic Mumford.CyclicPeriodField
open scoped Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable (b : CoverType) {n : ℕ}

private abbrev K := PrimitiveDeckField b
private abbrev I (n : ℕ) := Fin 2 ⊕ Fin n

def primitiveHermitianHyperbolicBlock : Matrix (Fin 2) (Fin 2) (K b) := !![0,1;1,0]

private theorem hyperbolicBlock_mul : primitiveHermitianHyperbolicBlock b *
    primitiveHermitianHyperbolicBlock b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [primitiveHermitianHyperbolicBlock,Matrix.mul_apply,Fin.sum_univ_two]

private theorem hyperbolicBlock_det : (primitiveHermitianHyperbolicBlock b).det = -1 := by
  simp [primitiveHermitianHyperbolicBlock,Matrix.det_fin_two]

/-- A normalized isotropic pair splits an actual hyperbolic block and
reduces the nonsingular Hermitian form by two dimensions. -/
theorem primitiveHermitian_split_plane_from_isotropic
    (A : Matrix (I n) (I n) (K b)) (hA : A.IsHermitian) (hAd : A.det ≠ 0)
    (v : I n → K b) (hv : v ≠ 0) (hQ : star v ⬝ᵥ (A *ᵥ v) = 0) :
    ∃ (U : Matrix (I n) (I n) (K b)) (B : Matrix (Fin n) (Fin n) (K b)),
      U.det ≠ 0 ∧ B.IsHermitian ∧ B.det ≠ 0 ∧
      Uᴴ * A * U = Matrix.fromBlocks (primitiveHermitianHyperbolicBlock b) 0 0 B ∧
      B.det = -(algebraMap ℚ (K b) (Algebra.norm ℚ U.det) * A.det) := by
  obtain ⟨S,_,hS⟩ := primitiveHermitian_hyperbolic_plane_of_isotropic b A hA hAd v hv hQ
  let J := primitiveHermitianHyperbolicBlock b
  let L : Matrix (Fin 2) (I n) (K b) := J * (Sᴴ * A)
  have hLS : L*S = 1 := by
    calc
      _ = J*(Sᴴ*A*S) := Matrix.mul_assoc J (Sᴴ*A) S
      _ = 1 := by rw [hS]; exact hyperbolicBlock_mul b
  let r := L.mulVecLin
  have hr : Function.Surjective r := by
    intro x
    refine ⟨S *ᵥ x,?_⟩
    change L *ᵥ (S *ᵥ x) = x
    rw [Matrix.mulVec_mulVec,hLS,Matrix.one_mulVec]
  have hKer : finrank (K b) r.ker = n := by
    have h := r.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hr,finrank_top] at h
    simp [Module.finrank_pi,Fintype.card_sum] at h
    omega
  let e := Module.finBasisOfFinrankEq (K b) r.ker hKer
  let W : Matrix (I n) (Fin n) (K b) := Matrix.of fun i j => (e j).val i
  have hW (x : Fin n → K b) : W *ᵥ x = (e.equivFun.symm x).val := by
    rw [e.equivFun_symm_apply]
    ext i
    simp [W,Matrix.mulVec,dotProduct,mul_comm]
  have hLW (x : Fin n → K b) : L *ᵥ (W *ᵥ x) = 0 := by
    rw [hW]
    exact (e.equivFun.symm x).property
  have hLW₀ : L*W = 0 := by
    apply Matrix.ext
    intro i j
    have h := congrFun (hLW (Pi.single j 1)) i
    rw [Matrix.mulVec_mulVec] at h
    simpa using h
  have hOrth : Sᴴ*A*W = 0 := by
    calc
      _ = (J*J)*(Sᴴ*A*W) := by rw [hyperbolicBlock_mul,Matrix.one_mul]
      _ = J*(L*W) := by simp [L,Matrix.mul_assoc]
      _ = 0 := by rw [hLW₀,Matrix.mul_zero]
  have hOrth' : Wᴴ*A*S = 0 := by
    have h := congrArg Matrix.conjTranspose hOrth
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      hA.eq,Matrix.conjTranspose_zero,← Matrix.mul_assoc] at h
    exact h
  let U := Matrix.fromCols S W
  let B := Wᴴ*A*W
  have hUH : B.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul W hA
  have hUi : Function.Injective U.mulVec := by
    intro x y hxy
    change Matrix.fromCols S W *ᵥ x = Matrix.fromCols S W *ᵥ y at hxy
    rw [Matrix.fromCols_mulVec,Matrix.fromCols_mulVec] at hxy
    have h := congrArg (L *ᵥ ·) hxy
    simp only [Matrix.mulVec_add,Matrix.mulVec_mulVec,hLS,Matrix.one_mulVec,hLW₀,
      Matrix.zero_mulVec,add_zero] at h
    have hXY : W *ᵥ (x ∘ Sum.inr) = W *ᵥ (y ∘ Sum.inr) := by
      rw [h] at hxy
      exact add_left_cancel hxy
    rw [hW,hW] at hXY
    have heq : x ∘ Sum.inr = y ∘ Sum.inr := e.equivFun.symm.injective (Subtype.ext hXY)
    funext i
    rcases i with i|i
    · exact congrFun h i
    · exact congrFun heq i
  have hUd : U.det ≠ 0 := (isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det U).mp (Matrix.mulVec_injective_iff_isUnit.mp hUi)))
  have hUc : Uᴴ = Matrix.fromRows Sᴴ Wᴴ := by
    ext i j
    rcases i with i|i <;> rfl
  have hUB : Uᴴ*A*U = Matrix.fromBlocks J 0 0 B := by
    rw [hUc,Matrix.fromRows_mul,show U = Matrix.fromCols S W from rfl,Matrix.fromRows_mul_fromCols,
      hS,hOrth,hOrth']
    rfl
  have hDet := congrArg Matrix.det hUB
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_fromBlocks_zero₁₂,hyperbolicBlock_det,
    Matrix.det_conjTranspose,mul_right_comm (star U.det) A.det U.det,
    ← primitiveDeck_norm_eq_star_mul b,neg_one_mul] at hDet
  refine ⟨U,B,hUd,hUH,?_,hUB,?_⟩
  · intro h
    rw [h,neg_zero] at hDet
    have hNorm : algebraMap ℚ (K b) (Algebra.norm ℚ U.det) ≠ 0 := by
      rw [primitiveDeck_norm_eq_star_mul]
      exact mul_ne_zero (star_ne_zero.mpr hUd) hUd
    exact (mul_ne_zero hNorm hAd) hDet
  · simpa only [neg_neg] using (congrArg Neg.neg hDet).symm

#print axioms primitiveHermitian_split_plane_from_isotropic

end

end MumfordUpstream.CyclicPeriodCompactCurve
