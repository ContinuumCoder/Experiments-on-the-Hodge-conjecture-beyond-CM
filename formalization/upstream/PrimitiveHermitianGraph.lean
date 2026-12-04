import MumfordUpstream.CyclicPeriodPrimitiveUnitaryField
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! A transversal isotropic graph in the difference of two Hermitian
spaces gives an actual isometry of the two spaces over the deck field. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Matrix Mumford.Cubic Mumford.CyclicPeriodField
open scoped Matrix

noncomputable section

variable (b : CoverType) {ι : Type*} [Fintype ι] [DecidableEq ι]
private abbrev K := PrimitiveDeckField b

private theorem primitiveHermitian_isometry_of_equal_pullbacks
    (A B X Y : Matrix ι ι (K b)) (hA : A.det ≠ 0) (hX : X.det ≠ 0)
    (h : Xᴴ*A*X = Yᴴ*B*Y) :
    ∃ U : Matrix ι ι (K b), U.det ≠ 0 ∧ Uᴴ*B*U = A := by
  have hXu : IsUnit X.det := isUnit_iff_ne_zero.mpr hX
  have hX' : X⁻¹.det ≠ 0 := (isUnit_iff_ne_zero.mp (Matrix.isUnit_nonsing_inv_det X hXu))
  have hY : Y.det ≠ 0 := by
    intro hy
    have he := congrArg Matrix.det h
    simp only [Matrix.det_mul, Matrix.det_conjTranspose, hy, mul_zero] at he
    exact (mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hX) hA) hX) he
  refine ⟨Y*X⁻¹,by rw [Matrix.det_mul]; exact mul_ne_zero hY hX',?_⟩
  calc
    (Y*X⁻¹)ᴴ*B*(Y*X⁻¹) = (X⁻¹)ᴴ*(Yᴴ*B*Y)*X⁻¹ := by rw [Matrix.conjTranspose_mul]; simp [mul_assoc]
    _ = (X⁻¹)ᴴ*(Xᴴ*A*X)*X⁻¹ := congrArg (fun K => (X⁻¹)ᴴ*K*X⁻¹) h.symm
    _ = ((X*X⁻¹)ᴴ)*A*(X*X⁻¹) := by rw [Matrix.conjTranspose_mul]; simp [mul_assoc]
    _ = A := by rw [Matrix.mul_nonsing_inv X hXu,Matrix.conjTranspose_one,one_mul,mul_one]

/-- The columns of an isotropic graph for `A ⊕ (-B)` give a genuine
isometry when projection onto the first summand is invertible. -/
theorem primitiveHermitian_isometry_of_transversal_graph
    (A B X Y : Matrix ι ι (K b)) (hA : A.det ≠ 0) (hX : X.det ≠ 0)
    (h : (Matrix.fromRows X Y)ᴴ * Matrix.fromBlocks A 0 0 (-B) * Matrix.fromRows X Y = 0) :
    ∃ U : Matrix ι ι (K b), U.det ≠ 0 ∧ Uᴴ*B*U = A := by
  have hStar : (Matrix.fromRows X Y)ᴴ = Matrix.fromCols Xᴴ Yᴴ := by
    ext i j
    cases j <;> rfl
  have hMul : Matrix.fromBlocks A 0 0 (-B) * Matrix.fromRows X Y =
      Matrix.fromRows (A*X) ((-B)*Y) := by
    rw [Matrix.fromBlocks_mul_fromRows]
    simp
  rw [Matrix.mul_assoc,hStar,hMul,Matrix.fromCols_mul_fromRows,neg_mul,mul_neg,← sub_eq_add_neg] at h
  have hp : Xᴴ*A*X = Yᴴ*B*Y := by
    simpa only [mul_assoc] using sub_eq_zero.mp h
  exact primitiveHermitian_isometry_of_equal_pullbacks b A B X Y hA hX hp

#print axioms primitiveHermitian_isometry_of_transversal_graph

end

end MumfordUpstream.CyclicPeriodCompactCurve
