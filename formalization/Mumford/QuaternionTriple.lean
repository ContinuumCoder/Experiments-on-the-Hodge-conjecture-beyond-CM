import Mumford.QuaternionSplit
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Tensor of the three split quaternion standards

In the basis of words of length three, the matrix of an elementary
tensor is the product of the entries at its three labels. Quaternion
conjugation exchanges a word with its complement. This gives the
intertwining and square relations used for the descent in §3.
-/

namespace Mumford.QuaternionTriple

open scoped Quaternion Matrix
open QuaternionSplit

abbrev Word := Fin 3 → Fin 2
abbrev Factors (L : Type*) := Fin 3 → Matrix (Fin 2) (Fin 2) L

variable {L : Type*} [Field L]

def tensorMatrix (A : Factors L) : Matrix Word Word L :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

theorem tensorMatrix_mul (A B : Factors L) : tensorMatrix A * tensorMatrix B = tensorMatrix (A * B) := by
  ext x y
  simp only [tensorMatrix, Matrix.mul_apply, Matrix.of_apply, Pi.mul_apply,
    Fintype.prod_sum, Finset.prod_mul_distrib]

theorem tensorMatrix_map (g : L ≃+* L) (A : Factors L) :
    (tensorMatrix A).map g = tensorMatrix fun i => (A i).map g := by
  ext x y
  simp [tensorMatrix, map_prod]

def reorder (π : Equiv.Perm (Fin 3)) (x : Word) : Word := x ∘ π

/-- Relabelling the tensor factors permutes both word coordinates. -/
theorem tensorMatrix_reorder (π : Equiv.Perm (Fin 3)) (A : Factors L) (x y : Word) :
    tensorMatrix A (reorder π x) (reorder π y) = tensorMatrix (A ∘ π.symm) x y := by
  change (∏ i, A i (x (π i)) (y (π i))) = ∏ i, A (π.symm i) (x i) (y i)
  simpa only [Equiv.symm_apply_apply, Function.comp_apply] using
    Equiv.prod_comp π (fun i => A (π.symm i) (x i) (y i))

def complement (x : Word) : Word := fun i => Equiv.swap 0 1 (x i)

@[simp] theorem complement_complement (x : Word) : complement (complement x) = x := by
  funext i
  simp [complement]

def weight (b : Fin 3 → L) (x : Word) : L := ∏ i, if x i = 0 then b i else 1

private theorem secondGenerator_entry (b : L) (i j : Fin 2) :
    secondGenerator b i j = if j = Equiv.swap 0 1 i then (if i = 0 then b else 1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [secondGenerator]

theorem tensorSecondGenerator_entry (b : Fin 3 → L) (x y : Word) :
    tensorMatrix (fun i => secondGenerator (b i)) x y = if y = complement x then weight b x else 0 := by
  classical
  by_cases h : y = complement x
  · subst y
    simp [tensorMatrix, secondGenerator_entry, complement, weight]
  · simp only [h, ↓reduceIte]
    have hne : ∃ i, y i ≠ Equiv.swap 0 1 (x i) := by
      by_contra! he
      exact h (funext he)
    obtain ⟨i, hi⟩ := hne
    change (∏ j, secondGenerator (b j) (x j) (y j)) = 0
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [secondGenerator_entry, hi]

theorem tensorSecondGenerator_mulVec (b : Fin 3 → L) (v : Word → L) (x : Word) :
    (tensorMatrix (fun i => secondGenerator (b i)) *ᵥ v) x = weight b x * v (complement x) := by
  classical
  simp only [Matrix.mulVec, dotProduct, tensorSecondGenerator_entry, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem weight_mul_complement (b : Fin 3 → L) (x : Word) : weight b x * weight b (complement x) = ∏ i, b i := by
  rw [weight, weight, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have h (a : Fin 2) : (if a = 0 then b i else 1) *
      (if Equiv.swap 0 1 a = 0 then b i else 1) = b i := by
    fin_cases a <;> simp
  exact h (x i)

/-- The product of the split quaternion generators intertwines the scalar
conjugate action of every elementary tensor with its original action. -/
theorem conjugation_intertwines_tensor (g : L ≃+* L) (r : L) (hr : g r = -r)
    (b : Fin 3 → L) (hb : ∀ i, g (b i) = b i) (a : ∀ i, ℍ[L, r ^ 2, b i])
    (h₀ : ∀ i, g (a i).re = (a i).re) (h₁ : ∀ i, g (a i).imI = (a i).imI)
    (h₂ : ∀ i, g (a i).imJ = (a i).imJ) (h₃ : ∀ i, g (a i).imK = (a i).imK) :
    tensorMatrix (fun i => secondGenerator (b i)) * (tensorMatrix (fun i => splitMap r (b i) (a i))).map g =
      tensorMatrix (fun i => splitMap r (b i) (a i)) * tensorMatrix (fun i => secondGenerator (b i)) := by
  rw [tensorMatrix_map, tensorMatrix_mul, tensorMatrix_mul]
  congr 1
  funext i
  exact conjugation_intertwines g r (b i) hr (hb i) (a i) (h₀ i) (h₁ i) (h₂ i) (h₃ i)

end Mumford.QuaternionTriple
