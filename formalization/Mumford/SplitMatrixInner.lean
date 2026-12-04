import Mumford.CorestrictionStandard
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Inner gauges for automorphisms of a split matrix algebra -/

namespace Mumford.SplitMatrixInner

open Matrix Module Mumford.CorestrictionNorm
open scoped MatrixGroups

noncomputable section

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Skolem–Noether for a split full matrix algebra, using the usual
matrix-column construction of the standard module. -/
theorem exists_innerMatrixAlgEquiv (φ : Matrix ι ι K ≃ₐ[K] Matrix ι ι K) :
    ∃ P : (Matrix ι ι K)ˣ, ∀ M : Matrix ι ι K, φ M * (↑P : Matrix ι ι K) = (↑P : Matrix ι ι K) * M := by
  let m : End K (ι → K) ≃ₐ[K] Matrix ι ι K := LinearMap.toMatrixAlgEquiv'
  let ρ := m.symm.toAlgHom.comp φ.toAlgHom
  let j₀ : ι := Classical.choice ‹Nonempty ι›
  obtain ⟨e, he⟩ := exists_standardMatrixActionEquiv ρ j₀ (Module.finrank_fintype_fun_eq_card K)
  let P : (Matrix ι ι K)ˣ := ⟨m e.toLinearMap, m e.symm.toLinearMap, by
    rw [← map_mul]
    refine (congrArg m ?_).trans m.map_one
    apply LinearMap.ext
    exact e.apply_symm_apply, by
    rw [← map_mul]
    refine (congrArg m ?_).trans m.map_one
    apply LinearMap.ext
    exact e.symm_apply_apply⟩
  refine ⟨P, fun M => ?_⟩
  have h (x : ι → K) : e ((m.symm M) x) = (m.symm (φ M)) (e x) := by
    change e (M.mulVec x) = ρ M (e x)
    exact he M x
  have hM : m.symm (φ M) * e.toLinearMap = e.toLinearMap * m.symm M := by
    apply LinearMap.ext
    intro x
    exact (h x).symm
  have h' := congrArg m hM
  simpa only [map_mul, AlgEquiv.apply_symm_apply, P] using h'

/-- Over an algebraically closed field, the inner gauge of an
automorphism of `M₂` can be chosen to have determinant one. -/
theorem exists_innerSL2 [IsAlgClosed K] (φ : Matrix (Fin 2) (Fin 2) K ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) :
    ∃ Q : SL(2, K), ∀ M : Matrix (Fin 2) (Fin 2) K, φ M * Q.val = Q.val * M := by
  obtain ⟨P, hP⟩ := exists_innerMatrixAlgEquiv φ
  let d := (↑P : Matrix (Fin 2) (Fin 2) K).det
  have hd : d ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit).ne_zero
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq d⁻¹ (n := 2) (by decide)
  let Q : SL(2, K) := ⟨a • (↑P : Matrix (Fin 2) (Fin 2) K), by
    simpa [Matrix.det_smul, ha, d] using inv_mul_cancel₀ hd⟩
  refine ⟨Q, fun M => ?_⟩
  change φ M * (a • (↑P : Matrix (Fin 2) (Fin 2) K)) = (a • (↑P : Matrix (Fin 2) (Fin 2) K)) * M
  rw [Matrix.mul_smul, Matrix.smul_mul, hP]

private def matrixCoefficientEquiv (σ : K ≃+* K) : Matrix (Fin 2) (Fin 2) K ≃+* Matrix (Fin 2) (Fin 2) K where
  __ := σ.toRingHom.mapMatrix
  invFun := σ.symm.toRingHom.mapMatrix
  left_inv M := by
    ext i j
    exact σ.symm_apply_apply (M i j)
  right_inv M := by
    ext i j
    exact σ.apply_symm_apply (M i j)

private theorem matrixCoefficientEquiv_scalar (σ : K ≃+* K) (x : K) :
    (matrixCoefficientEquiv σ).symm (algebraMap K (Matrix (Fin 2) (Fin 2) K) x) =
      algebraMap K (Matrix (Fin 2) (Fin 2) K) (σ.symm x) := by
  ext i j
  change σ.symm ((algebraMap K (Matrix (Fin 2) (Fin 2) K) x) i j) = _
  by_cases hij : i = j <;> simp [Matrix.algebraMap_matrix_apply, hij]

/-- A semilinear automorphism of the split two-dimensional matrix factor
is entrywise coefficient action followed by a determinant-one inner gauge. -/
theorem exists_semilinearInnerSL2 [IsAlgClosed K] (σ : K ≃+* K)
    (φ : Matrix (Fin 2) (Fin 2) K ≃+* Matrix (Fin 2) (Fin 2) K)
    (hφ : ∀ x : K, φ (algebraMap K (Matrix (Fin 2) (Fin 2) K) x) =
      algebraMap K (Matrix (Fin 2) (Fin 2) K) (σ x)) :
    ∃ Q : SL(2, K), ∀ M : Matrix (Fin 2) (Fin 2) K,
      φ M * Q.val = Q.val * σ.toRingHom.mapMatrix M := by
  let τ := matrixCoefficientEquiv σ
  let ψ : Matrix (Fin 2) (Fin 2) K ≃ₐ[K] Matrix (Fin 2) (Fin 2) K :=
    { __ := τ.symm.trans φ
      commutes' := fun x => by
        change φ (τ.symm (algebraMap K (Matrix (Fin 2) (Fin 2) K) x)) = _
        rw [matrixCoefficientEquiv_scalar, hφ, σ.apply_symm_apply] }
  obtain ⟨Q, hQ⟩ := exists_innerSL2 ψ
  refine ⟨Q, fun M => ?_⟩
  have h := hQ (τ M)
  change φ (τ.symm (τ M)) * Q.val = Q.val * τ M at h
  rw [τ.symm_apply_apply] at h
  exact h

#print axioms exists_innerMatrixAlgEquiv
#print axioms exists_innerSL2
#print axioms exists_semilinearInnerSL2

end

end Mumford.SplitMatrixInner
