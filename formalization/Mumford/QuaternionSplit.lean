import Mathlib.Algebra.QuaternionBasis
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! # Splitting of each quaternion factor

Over a field containing a square root of the first cyclic-algebra parameter,
the usual two-dimensional standard gives a matrix algebra. Conjugation of
the square root is implemented by the second quaternion generator. This
is the local comparison used before forming the three tensor factors in §3.
-/

namespace Mumford.QuaternionSplit

open scoped Matrix Quaternion

variable {K : Type*} [Field K]

def firstGenerator (r : K) : Matrix (Fin 2) (Fin 2) K := !![r, 0; 0, -r]

def secondGenerator (b : K) : Matrix (Fin 2) (Fin 2) K := !![0, b; 1, 0]

def splitBasis (r b : K) : QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) K) (r ^ 2) 0 b where
  i := firstGenerator r
  j := secondGenerator b
  k := !![0, r * b; -r, 0]
  i_mul_i := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [firstGenerator, Matrix.mul_apply, Fin.sum_univ_two, pow_two]
  j_mul_j := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [secondGenerator, Matrix.mul_apply, Fin.sum_univ_two]
  i_mul_j := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [firstGenerator, secondGenerator, Matrix.mul_apply, Fin.sum_univ_two]
  j_mul_i := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [firstGenerator, secondGenerator, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

def splitMap (r b : K) : ℍ[K, r ^ 2, b] →ₐ[K] Matrix (Fin 2) (Fin 2) K :=
  (splitBasis r b).liftHom

theorem splitMap_matrix (r b : K) (x : ℍ[K, r ^ 2, b]) :
    splitMap r b x = !![x.re + x.imI * r, b * (x.imJ + r * x.imK);
      x.imJ - r * x.imK, x.re - x.imI * r] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [splitMap, QuaternionAlgebra.Basis.lift, splitBasis, firstGenerator, secondGenerator,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.add_apply] <;> ring

private def fromMatrix (r b : K) (M : Matrix (Fin 2) (Fin 2) K) : ℍ[K, r ^ 2, b] :=
  ⟨(M 0 0 + M 1 1) / 2, (M 0 0 - M 1 1) / (2 * r),
    (M 0 1 / b + M 1 0) / 2, (M 0 1 / b - M 1 0) / (2 * r)⟩

/-- The split quaternion realizes the full two-by-two matrix algebra. -/
noncomputable def splitEquiv [CharZero K] (r b : K) (hr : r ≠ 0) (hb : b ≠ 0) :
    ℍ[K, r ^ 2, b] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K := by
  have hleft : Function.LeftInverse (fromMatrix r b) (splitMap r b) := by
    intro x
    rw [splitMap_matrix]
    ext <;> simp [fromMatrix] <;> field_simp <;> ring
  have hright : Function.RightInverse (fromMatrix r b) (splitMap r b) := by
    intro M
    rw [splitMap_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fromMatrix] <;> field_simp <;> ring
  exact AlgEquiv.ofBijective (splitMap r b) ⟨hleft.injective, hright.surjective⟩

/-- Changing the sign of the square root in the split matrix is intertwined
by the second quaternion generator. The coefficients of `x` lie in the
fixed field in the manuscript. -/
theorem conjugation_intertwines (g : K ≃+* K) (r b : K) (hr : g r = -r) (hb : g b = b)
    (x : ℍ[K, r ^ 2, b]) (hr₀ : g x.re = x.re) (hr₁ : g x.imI = x.imI)
    (hr₂ : g x.imJ = x.imJ) (hr₃ : g x.imK = x.imK) :
    secondGenerator b * (splitMap r b x).map g = splitMap r b x * secondGenerator b := by
  rw [splitMap_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two, secondGenerator,
      hr, hb, hr₀, hr₁, hr₂, hr₃] <;> ring

/-- If the chosen square root is fixed, coefficient conjugation is the
coefficient action on the split quaternion matrix, including its parameters. -/
theorem splitMap_coefficients (g : K ≃+* K) (r b : K) (hr : g r = r) (x : ℍ[K, r ^ 2, b]) :
    (splitMap r b x).map g = splitMap r (g b) ⟨g x.re, g x.imI, g x.imJ, g x.imK⟩ := by
  rw [splitMap_matrix, splitMap_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.map_apply, hr]

/-- If the chosen square root changes sign, the second generator accounts
for that sign on every coefficient-conjugated quaternion. -/
theorem splitMap_coefficients_opposite_root (g : K ≃+* K) (r b : K) (hr : g r = -r) (x : ℍ[K, r ^ 2, b]) :
    secondGenerator (g b) * (splitMap r b x).map g =
      splitMap r (g b) ⟨g x.re, g x.imI, g x.imJ, g x.imK⟩ * secondGenerator (g b) := by
  rw [splitMap_matrix, splitMap_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two, secondGenerator, hr] <;> ring

end Mumford.QuaternionSplit
