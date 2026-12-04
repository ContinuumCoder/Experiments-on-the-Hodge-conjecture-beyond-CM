import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! # Contraction of homogeneous projective volume

On projective four-space take a homogeneous coordinate vector `x`, a
representative `v` in the coordinate Euler cokernel, and three lifted
tangent vectors. Their determinant is the local expression for the
corresponding twisted three-form. It factors through every radial
quotient and under a change of frame scales as a section of `𝒪(3)`. -/

namespace Mumford.ProjectiveVolumeContraction

open Matrix

noncomputable section

variable {A : Type*} [CommRing A]

abbrev Vector := Fin 5 → A

def columnMatrix (c : Fin 5 → Vector (A := A)) : Matrix (Fin 5) (Fin 5) A :=
  Matrix.of fun r i => c i r

def volume (x v w₀ w₁ w₂ : Vector (A := A)) : A :=
  (columnMatrix ![x, v, w₀, w₁, w₂]).det

theorem det_columns_add_radial (c : Fin 5 → Vector (A := A)) (i : Fin 5) (hi : i ≠ 0) (a : A) :
    (columnMatrix (Function.update c i (c i + a • c 0))).det = (columnMatrix c).det := by
  have h : columnMatrix (Function.update c i (c i + a • c 0)) =
      (columnMatrix c).updateCol i (fun k => columnMatrix c k i + a • columnMatrix c k 0) := by
    ext r j
    by_cases hj : j = i <;> simp [columnMatrix, hj]
  rw [h]
  exact Matrix.det_updateCol_add_smul_self _ hi a

private theorem volume_add_radial_euler (x v w₀ w₁ w₂ : Vector (A := A)) (a : A) :
    volume x (v + a • x) w₀ w₁ w₂ = volume x v w₀ w₁ w₂ := by
  have h : Function.update ![x, v, w₀, w₁, w₂] (1 : Fin 5) (v + a • x) =
      ![x, v + a • x, w₀, w₁, w₂] := by
    ext j
    fin_cases j <;> rfl
  unfold volume
  rw [← h]
  exact det_columns_add_radial _ 1 (by decide) a

private theorem volume_add_radial_tangent₀ (x v w₀ w₁ w₂ : Vector (A := A)) (a : A) :
    volume x v (w₀ + a • x) w₁ w₂ = volume x v w₀ w₁ w₂ := by
  have h : Function.update ![x, v, w₀, w₁, w₂] (2 : Fin 5) (w₀ + a • x) =
      ![x, v, w₀ + a • x, w₁, w₂] := by
    ext j
    fin_cases j <;> rfl
  unfold volume
  rw [← h]
  exact det_columns_add_radial _ 2 (by decide) a

private theorem volume_add_radial_tangent₁ (x v w₀ w₁ w₂ : Vector (A := A)) (a : A) :
    volume x v w₀ (w₁ + a • x) w₂ = volume x v w₀ w₁ w₂ := by
  have h : Function.update ![x, v, w₀, w₁, w₂] (3 : Fin 5) (w₁ + a • x) =
      ![x, v, w₀, w₁ + a • x, w₂] := by
    ext j
    fin_cases j <;> rfl
  unfold volume
  rw [← h]
  exact det_columns_add_radial _ 3 (by decide) a

private theorem volume_add_radial_tangent₂ (x v w₀ w₁ w₂ : Vector (A := A)) (a : A) :
    volume x v w₀ w₁ (w₂ + a • x) = volume x v w₀ w₁ w₂ := by
  have h : Function.update ![x, v, w₀, w₁, w₂] (4 : Fin 5) (w₂ + a • x) =
      ![x, v, w₀, w₁, w₂ + a • x] := by
    ext j
    fin_cases j <;> rfl
  unfold volume
  rw [← h]
  exact det_columns_add_radial _ 4 (by decide) a

/-- The volume pairing is independent of every radial lift. -/
theorem volume_add_radial (x v w₀ w₁ w₂ : Vector (A := A)) (a b₀ b₁ b₂ : A) :
    volume x (v + a • x) (w₀ + b₀ • x) (w₁ + b₁ • x) (w₂ + b₂ • x) =
      volume x v w₀ w₁ w₂ := by
  rw [volume_add_radial_euler, volume_add_radial_tangent₀, volume_add_radial_tangent₁,
    volume_add_radial_tangent₂]

private theorem det_scale_columns (c : Fin 5 → Vector (A := A)) (s : Fin 5 → A) :
    (columnMatrix (fun j => s j • c j)).det = (∏ j, s j) * (columnMatrix c).det := by
  have h : columnMatrix (fun j => s j • c j) = columnMatrix c * Matrix.diagonal s := by
    ext i j
    simp [columnMatrix, Matrix.mul_diagonal, smul_eq_mul, mul_comm]
  rw [h, Matrix.det_mul, Matrix.det_diagonal, mul_comm]

/-- Scaling the homogeneous vector, Euler vector, and tangent vectors
by the transition of their respective bundles gives the cubic twist. -/
theorem volume_transition (x v w₀ w₁ w₂ : Vector (A := A)) (u : Aˣ) :
    volume ((↑u⁻¹ : A) • x) ((u : A) • v) ((↑u⁻¹ : A) • w₀)
      ((↑u⁻¹ : A) • w₁) ((↑u⁻¹ : A) • w₂) = (↑u⁻¹ : A) ^ 3 * volume x v w₀ w₁ w₂ := by
  let c : Fin 5 → Vector (A := A) := ![x, v, w₀, w₁, w₂]
  let s : Fin 5 → A := ![↑u⁻¹, ↑u, ↑u⁻¹, ↑u⁻¹, ↑u⁻¹]
  have hmul : (↑u⁻¹ : A) * (u : A) = 1 := Units.inv_mul u
  have hc : (fun j => s j • c j) = ![(↑u⁻¹ : A) • x, (u : A) • v,
      (↑u⁻¹ : A) • w₀, (↑u⁻¹ : A) • w₁, (↑u⁻¹ : A) • w₂] := by
    funext j
    fin_cases j <;> rfl
  unfold volume
  rw [← hc, det_scale_columns]
  change (∏ j, s j) * (columnMatrix c).det = _
  rw [show (∏ j, s j) = (↑u⁻¹ : A) ^ 3 by
    simp only [Fin.prod_univ_succ, s, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_unique,
      Fin.default_eq_zero, Finset.prod_singleton]
    linear_combination ((↑u⁻¹ : A) ^ 3) * hmul]

/-- The coordinate formula for lifting a tangent vector into the next
normalized chart. The correction sets its `j`th coordinate to zero. -/
def chartLift (x w : Vector (A := A)) (j : Fin 5) (u : Aˣ) : Vector (A := A) :=
  (↑u⁻¹ : A) • w + (-(↑u⁻¹ : A) * w j) • ((↑u⁻¹ : A) • x)

theorem chartLift_apply (x w : Vector (A := A)) (j k : Fin 5) (u : Aˣ) :
    chartLift x w j u k = (↑u⁻¹ : A) * w k - ((↑u⁻¹ : A) * x k) * ((↑u⁻¹ : A) * w j) := by
  simp only [chartLift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem chartLift_at_pivot (x w : Vector (A := A)) (j : Fin 5) (u : Aˣ) (hu : (u : A) = x j) :
    chartLift x w j u j = 0 := by
  rw [chartLift_apply, ← hu, Units.inv_mul, one_mul, sub_self]

/-- Transition for the volume pairing including the quotient-rule
corrections to all three tangent slots and a change of Euler lift. -/
theorem volume_chart_transition (x v w₀ w₁ w₂ : Vector (A := A)) (j : Fin 5) (u : Aˣ) (a : A) :
    volume ((↑u⁻¹ : A) • x) ((u : A) • v + a • ((↑u⁻¹ : A) • x))
      (chartLift x w₀ j u) (chartLift x w₁ j u) (chartLift x w₂ j u) =
      (↑u⁻¹ : A) ^ 3 * volume x v w₀ w₁ w₂ := by
  unfold chartLift
  rw [volume_add_radial, volume_transition]

/-- The (3)-by-(3) minor of the three tangent vectors, on omission
of the pivot (i) and the (j)th row among the remaining four. -/
def tangentMinor (w₀ w₁ w₂ : Vector (A := A)) (i : Fin 5) (j : Fin 4) :
    Matrix (Fin 3) (Fin 3) A :=
  Matrix.of fun a b => (![w₀, w₁, w₂] : Fin 3 → Vector (A := A)) b (i.succAbove (j.succAbove a))

/-- The local volume coefficients are the signed coordinates of the
Euler quotient in the ordered exterior basis of the standard chart. -/
theorem volume_chart_cofactors (x v w₀ w₁ w₂ : Vector (A := A)) (i : Fin 5)
    (hx : x i = 1) (h₀ : w₀ i = 0) (h₁ : w₁ i = 0) (h₂ : w₂ i = 0) :
    volume x v w₀ w₁ w₂ =
      ∑ j : Fin 4, (-1 : A) ^ (i.val + j.val) *
        (v (i.succAbove j) - x (i.succAbove j) * v i) * (tangentMinor w₀ w₁ w₂ i j).det := by
  let v' := v + (-v i) • x
  have hv : v' i = 0 := by
    simp [v', Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx]
  rw [← volume_add_radial_euler x v w₀ w₁ w₂ (-v i)]
  let M := columnMatrix ![x, v', w₀, w₁, w₂]
  change M.det = _
  rw [Matrix.det_succ_row M i]
  rw [Finset.sum_eq_single (0 : Fin 5)]
  · have hM : M i 0 = 1 := hx
    have hcol : (0 : Fin 5).succAbove = Fin.succ := funext Fin.zero_succAbove
    rw [hM, mul_one, hcol, Matrix.det_succ_column_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hm : M.submatrix i.succAbove Fin.succ j 0 = v' (i.succAbove j) := rfl
    have hm' : (M.submatrix i.succAbove Fin.succ).submatrix j.succAbove Fin.succ =
        tangentMinor w₀ w₁ w₂ i j := by
      ext a b
      fin_cases b <;> rfl
    rw [hm, hm', pow_add]
    simp only [Fin.val_zero, v', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · intro j _ hj
    have hM : M i j = 0 := by
      fin_cases j <;> simp_all [M, columnMatrix]
    simp only [hM, mul_zero, zero_mul]
  · simp

#print axioms det_columns_add_radial
#print axioms volume_add_radial
#print axioms chartLift_at_pivot
#print axioms volume_chart_transition
#print axioms volume_chart_cofactors

end

end Mumford.ProjectiveVolumeContraction
