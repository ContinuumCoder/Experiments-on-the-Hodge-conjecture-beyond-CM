import Mumford.QuaternionSectorGalois
import Mumford.SeparabilityTensor

/-! Cancellation of the cubic permutation sign in the exterior tensor
norm. The determinant of the three labelled embeddings is a nonzero
coordinate of the exterior line of the cubic algebra. -/

namespace Mumford.QuaternionSector

open Module Matrix
open Mumford.SeparabilityTensor

noncomputable section

variable {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [FiniteDimensional K E] [Algebra.IsSeparable K E] [IsAlgClosed L]

/-- Evaluation of a cubic field basis in the ordered embeddings, before
taking its top exterior coordinate. -/
def orientationMatrix (b : Basis (Fin 3) K E) (τ : Fin 3 → E →ₐ[K] L) : Matrix (Fin 3) (Fin 3) L :=
  Matrix.of fun i j => τ i (b j)

omit [FiniteDimensional K E] [Algebra.IsSeparable K E] [IsAlgClosed L] in
/-- Relabelling the three embeddings acts on the exterior coordinate of
their evaluation map by the permutation sign. -/
theorem orientationMatrix_det_galois (b : Basis (Fin 3) K E) (τ : Fin 3 ≃ (E →ₐ[K] L))
    (σ : L ≃ₐ[K] L) :
    σ (orientationMatrix b τ).det =
      ((Equiv.Perm.sign (embeddingPerm τ σ) : ℤ) : L) * (orientationMatrix b τ).det := by
  have h : (orientationMatrix b τ).map σ = (orientationMatrix b τ).submatrix (embeddingPerm τ σ) id := by
    ext i j
    exact embeddingPerm_apply τ σ i (b j)
  rw [σ.map_det]
  change ((orientationMatrix b τ).map σ).det = _
  rw [h, Matrix.det_permute]

/-- The actual orientation coordinate is nonzero. The trace-dual
evaluation matrix supplies a right inverse. -/
theorem orientationMatrix_det_ne_zero (b : Basis (Fin 3) K E) (τ : Fin 3 ≃ (E →ₐ[K] L)) :
    (orientationMatrix b τ).det ≠ 0 := by
  classical
  let M := orientationMatrix b τ
  let N := (orientationMatrix b.traceDual τ)ᵀ
  have h : M * N = 1 := by
    ext i j
    have he := separabilityTensor_evaluate b (τ i) (τ j)
    have hf : (∑ l, τ i (b l) * τ j (b.traceDual l)) = if i = j then 1 else 0 := by
      simpa [separabilityTensor, τ.injective.eq_iff] using he
    simpa [M, N, orientationMatrix, Matrix.mul_apply, Matrix.one_apply] using hf
  have hh := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at hh
  intro hz
  change (orientationMatrix b τ).det * N.det = (1 : L) at hh
  rw [hz, zero_mul] at hh
  exact zero_ne_one hh

omit [FiniteDimensional K E] [Algebra.IsSeparable K E] [IsAlgClosed L] in
/-- Dividing by the exterior coordinate of the cubic basis cancels the
same sign in the three-factor wedges, with the coefficient action kept
semilinear. -/
theorem orientation_rescale_galois {V : Type*} [AddCommGroup V] [Module L V]
    (b : Basis (Fin 3) K E) (τ : Fin 3 ≃ (E →ₐ[K] L)) (σ : L ≃ₐ[K] L)
    (C : V →ₛₗ[σ.toRingHom] V) (v w : V)
    (h : C v = ((Equiv.Perm.sign (embeddingPerm τ σ) : ℤ) : L) • w) :
    C ((orientationMatrix b τ).det⁻¹ • v) = (orientationMatrix b τ).det⁻¹ • w := by
  let a := ((Equiv.Perm.sign (embeddingPerm τ σ) : ℤ) : L)
  let d := (orientationMatrix b τ).det
  have ha : IsUnit a := (Equiv.Perm.sign (embeddingPerm τ σ)).isUnit.map (Int.castRingHom L)
  change C (d⁻¹ • v) = d⁻¹ • w
  rw [map_smulₛₗ, h, smul_smul]
  change (σ d⁻¹ * a) • w = d⁻¹ • w
  rw [map_inv₀, orientationMatrix_det_galois b τ σ]
  congr 1
  change (a * d)⁻¹ * a = d⁻¹
  rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ ha.ne_zero, mul_one]

#print axioms orientationMatrix_det_galois
#print axioms orientationMatrix_det_ne_zero
#print axioms orientation_rescale_galois

end

end Mumford.QuaternionSector
