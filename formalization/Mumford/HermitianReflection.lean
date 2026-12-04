import Mumford.HermitianDensity

/-! # Reflections of a diagonal Hermitian space

An explicit unitary reflection in a positive vector will be used to move
between marked points of the complex ball. Its preservation identity is
valid in any signature.
-/

namespace Mumford.HermitianReflection

noncomputable section

open Matrix

variable {ι : Type*} [Fintype ι]

def form (h : ι → ℝ) (x y : ι → ℂ) : ℂ := ∑ i, star (x i) * (h i : ℂ) * y i

theorem form_swap_star (h : ι → ℝ) (x y : ι → ℂ) : star (form h x y) = form h y x := by
  rw [form, star_sum, form]
  apply Finset.sum_congr rfl
  intro i _
  simp
  ring

@[simp] theorem form_add_left (h : ι → ℝ) (x y v : ι → ℂ) :
    form h (x + y) v = form h x v + form h y v := by
  simp only [form, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

@[simp] theorem form_add_right (h : ι → ℝ) (x y v : ι → ℂ) :
    form h x (y + v) = form h x y + form h x v := by
  simp only [form, Pi.add_apply, mul_add, Finset.sum_add_distrib]

@[simp] theorem form_sub_left (h : ι → ℝ) (x y v : ι → ℂ) :
    form h (x - y) v = form h x v - form h y v := by
  simp only [form, Pi.sub_apply, star_sub, sub_mul, Finset.sum_sub_distrib]

@[simp] theorem form_sub_right (h : ι → ℝ) (x y v : ι → ℂ) :
    form h x (y - v) = form h x y - form h x v := by
  simp only [form, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

@[simp] theorem form_smul_left (h : ι → ℝ) (c : ℂ) (x y : ι → ℂ) :
    form h (c • x) y = star c * form h x y := by
  simp only [form, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

@[simp] theorem form_smul_right (h : ι → ℝ) (c : ℂ) (x y : ι → ℂ) :
    form h x (c • y) = c * form h x y := by
  simp only [form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

def reflect (h : ι → ℝ) (v x : ι → ℂ) : ι → ℂ := x - (2 * form h v x / form h v v) • v

theorem form_reflect (h : ι → ℝ) (v : ι → ℂ) (hv : form h v v ≠ 0) (x y : ι → ℂ) :
    form h (reflect h v x) (reflect h v y) = form h x y := by
  simp only [reflect, form_sub_left, form_sub_right, form_smul_left, form_smul_right,
    star_div₀, star_mul, star_ofNat, form_swap_star]
  field_simp [hv]
  ring

theorem reflect_involutive (h : ι → ℝ) (v : ι → ℂ) (hv : form h v v ≠ 0) :
    Function.Involutive (reflect h v) := by
  intro x
  let c := 2 * form h v x / form h v v
  have hc : form h v (reflect h v x) = -form h v x := by
    rw [reflect, form_sub_right, form_smul_right, div_mul_cancel₀ _ hv]
    ring
  rw [reflect, hc]
  change x - c • v - (2 * (-form h v x) / form h v v) • v = x
  rw [show 2 * (-form h v x) / form h v v = -c by simp [c, neg_div]]
  simp

variable [DecidableEq ι]

def reflectionMatrix (h : ι → ℝ) (v : ι → ℂ) : Matrix ι ι ℂ :=
  1 - (2 / form h v v) • vecMulVec v (fun i => star (v i) * (h i : ℂ))

theorem reflectionMatrix_mulVec (h : ι → ℝ) (v x : ι → ℂ) :
    (reflectionMatrix h v).mulVec x = reflect h v x := by
  rw [reflectionMatrix, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  rw [Matrix.vecMulVec_mulVec]
  funext i
  change x i - (2 / form h v v) * (v i * form h v x) =
    x i - (2 * form h v x / form h v v) * v i
  ring

theorem form_on_basis (h : ι → ℝ) (i j : ι) :
    form h (Pi.single i 1) (Pi.single j 1) = diagonal (fun k => (h k : ℂ)) i j := by
  by_cases hij : i = j
  · subst j
    rw [form, diagonal_apply_eq, Finset.sum_eq_single i]
    · simp
    · intro a _ ha
      simp [Pi.single_eq_of_ne ha]
    · simp
  · rw [diagonal_apply_ne _ hij, form]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : a = i
    · subst a
      simp [Pi.single_eq_of_ne hij]
    · simp [Pi.single_eq_of_ne ha]

/-- The reflection matrix preserves the actual diagonal Hermitian form. -/
theorem reflectionMatrix_unitary (h : ι → ℝ) (v : ι → ℂ) (hv : form h v v ≠ 0) :
    star (reflectionMatrix h v) * diagonal (fun i => (h i : ℂ)) * reflectionMatrix h v =
      diagonal (fun i => (h i : ℂ)) := by
  let R := reflectionMatrix h v
  apply Matrix.ext
  intro i j
  have he := form_reflect h v hv (Pi.single i 1) (Pi.single j 1)
  rw [← reflectionMatrix_mulVec, ← reflectionMatrix_mulVec, form_on_basis] at he
  change ((star R * diagonal (fun k => (h k : ℂ))) * R) i j = _
  rw [Matrix.mul_apply]
  simpa only [R, form, Matrix.mul_diagonal, Matrix.star_apply, Matrix.mulVec_single_one, Matrix.col,
    Matrix.transpose_apply] using he

end

end Mumford.HermitianReflection
