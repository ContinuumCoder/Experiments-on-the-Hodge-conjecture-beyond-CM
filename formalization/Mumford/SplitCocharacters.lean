import Mumford.RankOneTorusContraction

/-! # Continuous cocharacters from split determinant-one factors -/

namespace Mumford.SplitCocharacters

open Matrix Mumford.RankOneTorusContraction
open scoped MatrixGroups

noncomputable section

private abbrev SL₂ := SL(2, ℂ)

/-- The determinant-one diagonal torus as a homomorphism. -/
def diagonalHom : ℂˣ →* SL₂ where
  toFun := diagonalUnit
  map_one' := by
    apply Subtype.ext
    change (diagonalUnit 1).val = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SpecialLinearGroup.diag2_coe']
  map_mul' z w := by
    apply Subtype.ext
    change (diagonalUnit (z * w)).val = (diagonalUnit z).val * (diagonalUnit w).val
    simp only [SpecialLinearGroup.diag2_coe]
    rw [Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    fin_cases i <;> simp [mul_comm]

private theorem continuous_diagonalHom : Continuous diagonalHom := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j
  · simpa [diagonalHom, SpecialLinearGroup.diag2_coe'] using (Units.continuous_val (M := ℂ))
  · simpa [diagonalHom, SpecialLinearGroup.diag2_coe'] using (continuous_const (X := ℂˣ) (y := (0 : ℂ)))
  · simpa [diagonalHom, SpecialLinearGroup.diag2_coe'] using (continuous_const (X := ℂˣ) (y := (0 : ℂ)))
  · simpa [diagonalHom, SpecialLinearGroup.diag2_coe'] using (Units.continuous_coe_inv (M := ℂ))

/-- A gauged torus with only one nontrivial factor. Rescaling a gauge to
determinant one leaves its conjugation unchanged. -/
def supportedTorus (i : Fin 3) (a : SL₂) : ℂˣ →* (Fin 3 → SL₂) :=
  (MonoidHom.mulSingle (fun _ : Fin 3 => SL₂) i).comp ((MulAut.conj a).toMonoidHom.comp diagonalHom)

theorem supportedTorus_apply (i : Fin 3) (a : SL₂) (z : ℂˣ) :
    supportedTorus i a z = Pi.mulSingle i (a * diagonalUnit z * a⁻¹) := rfl

theorem continuous_supportedTorus (i : Fin 3) (a : SL₂) : Continuous (supportedTorus i a) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · subst j
    simp only [supportedTorus_apply, Pi.mulSingle_eq_same]
    exact (continuous_const.mul continuous_diagonalHom).mul continuous_const
  · simp only [supportedTorus_apply, Pi.mulSingle_eq_of_ne h]
    exact continuous_const

#print axioms continuous_supportedTorus

end

end Mumford.SplitCocharacters
