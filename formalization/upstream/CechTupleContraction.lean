import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Abel

/-! The augmented cochain complex on all tuples of a nonempty set is
contractible. Tuple length zero denotes the augmentation. -/

namespace Mumford.CechTupleContraction

open scoped BigOperators

variable {R I M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Alternating deletion of one entry in each tuple. -/
def differential (n : ℕ) : ((Fin n → I) → M) →ₗ[R] ((Fin (n + 1) → I) → M) where
  toFun f t := ∑ j : Fin (n + 1), (-1 : ℤ) ^ j.val • f (t ∘ j.succAbove)
  map_add' f g := by
    funext t
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    funext t
    let m : M →+ M := ⟨⟨fun x => r • x, smul_zero r⟩, smul_add r⟩
    change (∑ j : Fin (n + 1), (-1 : ℤ) ^ j.val • r • f (t ∘ j.succAbove)) =
      m (∑ j : Fin (n + 1), (-1 : ℤ) ^ j.val • f (t ∘ j.succAbove))
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact smul_comm _ _ _

/-- Evaluate on the tuple with a fixed first entry to contract each row. -/
def prepend (i : I) (n : ℕ) : ((Fin (n + 1) → I) → M) →ₗ[R] ((Fin n → I) → M) where
  toFun f t := f (Fin.cons i t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem differential_prepend_add_prepend_differential (i : I) (n : ℕ)
    (f : (Fin (n + 1) → I) → M) :
    differential (R := R) n (prepend (R := R) i n f) +
      prepend (R := R) i (n + 1) (differential (R := R) (n + 1) f) = f := by
  funext t
  change (∑ j : Fin (n + 1), (-1 : ℤ) ^ j.val • f (Fin.cons i (t ∘ j.succAbove))) +
    (∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val • f (Fin.cons i t ∘ j.succAbove)) = f t
  conv_lhs => arg 2; rw [Fin.sum_univ_succ]
  have hz : Fin.cons i t ∘ (0 : Fin (n + 2)).succAbove = t := by
    funext j
    simp
  simp only [Fin.val_zero, pow_zero, one_zsmul, hz, Fin.val_succ, pow_succ,
    mul_neg, mul_one, neg_zsmul, Fin.cons_comp_succ_succAbove]
  rw [Finset.sum_neg_distrib]
  have hremove (j : Fin (n + 1)) : j.removeNth t = t ∘ j.succAbove := rfl
  simp only [hremove]
  abel

private theorem prepend_differential (i : I) (n : ℕ) (f : (Fin (n + 1) → I) → M) :
    prepend (R := R) i (n + 1) (differential (R := R) (n + 1) f) =
      f - differential (R := R) n (prepend (R := R) i n f) := by
  exact eq_sub_of_add_eq ((add_comm _ _).trans
    (differential_prepend_add_prepend_differential (R := R) i n f))

/-- The differential squares to zero. Contracting with the first entry
reduces the assertion to one shorter tuple. -/
theorem differential_squared (n : ℕ) (f : (Fin n → I) → M) :
    differential (R := R) (n + 1) (differential (R := R) n f) = 0 := by
  induction n with
  | zero =>
    funext t
    have hconst (v : Fin 1 → I) : differential (R := R) 0 f v = f Fin.elim0 := by
      change (∑ j : Fin 1, (-1 : ℤ) ^ j.val • f (v ∘ j.succAbove)) = f Fin.elim0
      rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_zsmul]
      exact congrArg f (Subsingleton.elim _ _)
    change (∑ j : Fin 2, (-1 : ℤ) ^ j.val • differential (R := R) 0 f (t ∘ j.succAbove)) = 0
    simp [hconst, Fin.sum_univ_two]
  | succ n ih =>
    funext t
    let i := t 0
    let u := Fin.tail t
    have ht : Fin.cons i u = t := by simp [i, u]
    rw [← ht]
    change prepend (R := R) i (n + 2)
      (differential (R := R) (n + 2) (differential (R := R) (n + 1) f)) u = 0
    rw [prepend_differential, prepend_differential, map_sub, ih, sub_zero, sub_self]
    rfl

/-- The displayed homotopy gives a primitive for every cocycle on
the augmented simplex. -/
theorem exact_at_positive_length (i : I) (n : ℕ)
    (f : (Fin (n + 1) → I) → M)
    (hf : differential (R := R) (n + 1) f = 0) :
    differential (R := R) n (prepend (R := R) i n f) = f := by
  simpa [hf] using differential_prepend_add_prepend_differential (R := R) i n f

#print axioms exact_at_positive_length

end Mumford.CechTupleContraction
