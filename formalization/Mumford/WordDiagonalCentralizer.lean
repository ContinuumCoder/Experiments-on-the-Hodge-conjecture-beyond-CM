import Mathlib

/-! # The joint diagonal centralizer of the independent rank-one tori -/

namespace Mumford.WordDiagonalCentralizer

open Matrix

noncomputable section

variable {K L : Type*} [Field K] [Fintype L] [DecidableEq L]

private abbrev Word (L : Type*) := L → Fin 2

/-- On binary words, a circle element with distinct diagonal values
in each separate factor distinguishes every pair of basis vectors. -/
def oneCoordinateDiagonal (a b : K) (l : L) : Matrix (Word L) (Word L) K :=
  Matrix.diagonal fun w => if w l = 0 then a else b

/-- An operator commuting with all independent two-weight circles on the
word basis has zero off-diagonal entries. -/
theorem diagonal_of_commute_all_coordinates (a b : K) (hab : a ≠ b)
    (T : Matrix (Word L) (Word L) K)
    (hT : ∀ l : L, Commute (oneCoordinateDiagonal a b l) T) :
    T = Matrix.diagonal (fun w => T w w) := by
  ext x y
  by_cases hxy : x = y
  · subst y
    simp
  · obtain ⟨l, hl⟩ : ∃ l : L, x l ≠ y l := by
      by_contra! h
      exact hxy (funext h)
    have hd : (if x l = 0 then a else b) ≠ (if y l = 0 then a else b) := by
      generalize hx : x l = r at hl ⊢
      generalize hy : y l = s at hl ⊢
      fin_cases r <;> fin_cases s <;> simp_all [Ne.symm]
    have hE := congrArg (fun M : Matrix (Word L) (Word L) K => M x y) (hT l).eq
    rw [oneCoordinateDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal] at hE
    have h0 : ((if x l = 0 then a else b) - (if y l = 0 then a else b)) * T x y = 0 := by
      rw [sub_mul, sub_eq_zero]
      exact hE.trans (mul_comm _ _)
    rw [Matrix.diagonal_apply_ne _ hxy]
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hd)

/-- A pairwise commuting collection containing the independent circle
entries has the full diagonal algebra as its joint matrix centralizer. -/
theorem centralizer_eq_diagonal (a b : K) (hab : a ≠ b)
    (S : Set (Matrix (Word L) (Word L) K)) (hS : ∀ l, oneCoordinateDiagonal a b l ∈ S)
    (hComm : ∀ X ∈ S, ∀ Y ∈ S, Commute X Y) (T : Matrix (Word L) (Word L) K) :
    (∀ X ∈ S, Commute X T) ↔ T = Matrix.diagonal (fun w => T w w) := by
  constructor
  · intro h
    exact diagonal_of_commute_all_coordinates a b hab T (fun l => h _ (hS l))
  · intro h X hX
    have hx := diagonal_of_commute_all_coordinates a b hab X (fun l => hComm _ (hS l) _ hX)
    change X * T = T * X
    calc
      X * T = Matrix.diagonal (fun w => X w w) * Matrix.diagonal (fun w => T w w) := congrArg₂ (· * ·) hx h
      _ = Matrix.diagonal (fun w => T w w) * Matrix.diagonal (fun w => X w w) := by
        simp only [Matrix.diagonal_mul_diagonal, mul_comm]
      _ = T * X := (congrArg₂ (· * ·) h hx).symm

#print axioms centralizer_eq_diagonal

end

end Mumford.WordDiagonalCentralizer
