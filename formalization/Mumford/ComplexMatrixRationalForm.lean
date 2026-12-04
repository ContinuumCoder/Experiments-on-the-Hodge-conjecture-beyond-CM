import Mumford.ComplexRationalFrame
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Rational descent of stable complex matrix algebras -/

namespace Mumford.ComplexMatrixRationalForm

open Matrix Module Mumford.ComplexLinearDescent
open scoped TensorProduct

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def matrixCoefficient : Matrix ι ι ℚ →ₐ[ℚ] Matrix ι ι ℂ where
  __ := (algebraMap ℚ ℂ).mapMatrix
  commutes' q := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, h]

/-- The actual rational matrices in a complex matrix algebra. -/
def rationalMatrixAlgebra (D : Subalgebra ℂ (Matrix ι ι ℂ)) : Subalgebra ℚ (Matrix ι ι ℚ) :=
  (D.restrictScalars ℚ).comap matrixCoefficient

def rationalMatrixInclusion (D : Subalgebra ℂ (Matrix ι ι ℂ)) : rationalMatrixAlgebra D →ₐ[ℚ] D :=
  (matrixCoefficient.comp (rationalMatrixAlgebra D).val).codRestrict (D.restrictScalars ℚ) fun x => x.property

theorem rationalMatrixInclusion_injective (D : Subalgebra ℂ (Matrix ι ι ℂ)) :
    Function.Injective (rationalMatrixInclusion D) := by
  intro x y h
  apply Subtype.ext
  ext i j
  apply (algebraMap ℚ ℂ).injective
  exact congrArg (fun M : D => M.val i j) h

private def arrayMatrix (K : Type*) [Field K] : (ι × ι → K) ≃ₗ[K] Matrix ι ι K where
  toFun x := fun i j => x (i,j)
  invFun M := fun ij => M ij.1 ij.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The native rational form of a Galois-stable complex matrix algebra
recovers the complex algebra by scalar extension. -/
theorem exists_rationalMatrixAlgebra_baseChange (D : Subalgebra ℂ (Matrix ι ι ℂ))
    (hD : ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) (X : Matrix ι ι ℂ), X ∈ D → σ.toRingHom.mapMatrix X ∈ D) :
    ∃ F : (ℂ ⊗[ℚ] rationalMatrixAlgebra D) ≃ₐ[ℂ] D,
      ∀ A : rationalMatrixAlgebra D, F ((1 : ℂ) ⊗ₜ[ℚ] A) = rationalMatrixInclusion D A := by
  let V := D.toSubmodule.comap (arrayMatrix ℂ).toLinearMap
  have hV (σ : ℂ ≃ₐ[ℚ] ℂ) (x : ι × ι → ℂ) (hx : x ∈ V) : (fun i => σ (x i)) ∈ V :=
    hD σ _ hx
  obtain ⟨f, hf⟩ := exists_rationalForm_baseChange V hV
  let eC : V ≃ₗ[ℂ] D :=
    { toFun := fun x => ⟨arrayMatrix ℂ x.val, x.property⟩
      invFun := fun x => ⟨(arrayMatrix ℂ).symm x.val, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eQ : rationalMatrixAlgebra D ≃ₗ[ℚ] rationalForm V :=
    { toFun := fun x => ⟨(arrayMatrix ℚ).symm x.val, x.property⟩
      invFun := fun x => ⟨arrayMatrix ℚ x.val, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e := ((eQ.baseChange ℚ ℂ _ _).trans f).trans eC
  let F := (rationalMatrixInclusion D).liftEquiv ℚ ℂ _ _
  have he (A : rationalMatrixAlgebra D) : e ((1 : ℂ) ⊗ₜ[ℚ] A) = rationalMatrixInclusion D A := by
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, hf]
    rfl
  have hF : F.toLinearMap = e.toLinearMap := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c A =>
      have h := map_smul e c ((1 : ℂ) ⊗ₜ[ℚ] A)
      rw [he, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h
      exact h.symm
  have hb : Function.Bijective F := by
    change Function.Bijective F.toLinearMap
    rw [hF]
    exact e.bijective
  refine ⟨AlgEquiv.ofBijective F hb, fun A => ?_⟩
  change F ((1 : ℂ) ⊗ₜ[ℚ] A) = _
  rw [AlgHom.liftEquiv_tmul, one_smul]

#print axioms exists_rationalMatrixAlgebra_baseChange

end

end Mumford.ComplexMatrixRationalForm
