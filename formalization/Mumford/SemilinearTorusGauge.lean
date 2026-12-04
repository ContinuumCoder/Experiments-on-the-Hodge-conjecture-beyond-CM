import Mumford.SplitCocharacters
import Mumford.SplitMatrixInner

/-! # Reparametrizing a semilinear image of the diagonal torus -/

namespace Mumford.SemilinearTorusGauge

open Matrix Mumford.RankOneTorusContraction Mumford.SplitMatrixInner Mumford.SplitCocharacters
open scoped MatrixGroups

noncomputable section

private abbrev SL₂ := SL(2, ℂ)
private abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ

private theorem matrixCoeff_diagonal (σ : ℂ ≃+* ℂ) (z : ℂˣ) :
    σ.toRingHom.mapMatrix (diagonalUnit z).val =
      (diagonalUnit (Units.mapEquiv σ.toMulEquiv z)).val := by
  simp only [SpecialLinearGroup.diag2_coe']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Units.mapEquiv]

/-- A semilinear invertible factor substitution sends the diagonal torus
to one continuously parametrized conjugate torus. The field automorphism
only reparametrizes its image set. -/
theorem exists_gaugedDiagonalImage (σ : ℂ ≃+* ℂ) (φ : M₂ ≃+* M₂)
    (hφ : ∀ x : ℂ, φ (algebraMap ℂ M₂ x) = algebraMap ℂ M₂ (σ x)) :
    ∃ Q : SL₂, Set.range (fun z : ℂˣ => φ (diagonalUnit z).val) =
      Set.range (fun z : ℂˣ => (Q * diagonalHom z * Q⁻¹).val) := by
  obtain ⟨Q, hQ⟩ := exists_semilinearInnerSL2 σ φ hφ
  let e := Units.mapEquiv σ.toMulEquiv
  have hf (z : ℂˣ) : φ (diagonalUnit z).val = (Q * diagonalHom (e z) * Q⁻¹).val := by
    have he := hQ (diagonalUnit z).val
    rw [matrixCoeff_diagonal] at he
    have hv := congrArg (fun M : M₂ => M * (Q⁻¹).val) he
    have hInv : Q.val * (Q⁻¹).val = (1 : M₂) := by
      change (Q * Q⁻¹).val = 1
      rw [mul_inv_cancel]
      rfl
    change φ (diagonalUnit z).val = Q.val * (diagonalUnit (e z)).val * (Q⁻¹).val
    rwa [mul_assoc (φ (diagonalUnit z).val), hInv, mul_one] at hv
  refine ⟨Q, ?_⟩
  ext M
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨e z, (hf z).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := e.surjective z
    exact ⟨w, hf w⟩

#print axioms exists_gaugedDiagonalImage

end

end Mumford.SemilinearTorusGauge
