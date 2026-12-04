import Mumford.PeriodDensity
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Vandermonde

/-! # The trace-form scale at the real places

Vandermonde interpolation and density of rational coefficients allow a
single element of the field to prescribe signs at all the chosen real
embeddings. This is the weak approximation step in §3.
-/

namespace Mumford.RealEmbeddings

open Matrix

variable {F : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]

theorem dense_values_of_real_embeddings {n : ℕ}
    (σ : Fin n → F →ₐ[ℚ] ℝ) (hinj : Function.Injective σ) :
    DenseRange (fun t : F => fun i => σ i t) := by
  let b := Field.powerBasisOfFiniteOfSeparable ℚ F
  let z : Fin n → ℝ := fun i => σ i b.gen
  have hz : Function.Injective z := by
    intro i j h
    exact hinj (b.algHom_ext h)
  let A := Matrix.vandermonde z
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j h
    exact sub_ne_zero.mpr (hz.ne (Finset.mem_Ioi.mp h).ne')
  let eval (q : Fin n → ℝ) := A *ᵥ q
  have hcont : Continuous eval := by
    exact continuous_const.matrix_mulVec continuous_id
  have hsurj : Function.Surjective eval := by
    intro w
    refine ⟨A⁻¹ *ᵥ w, ?_⟩
    change A *ᵥ A⁻¹ *ᵥ w = w
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  have hrat : DenseRange (fun r : ℚ => (r : ℝ)) := Rat.denseRange_cast
  have hdense := hsurj.denseRange.comp (DenseRange.piMap fun _ : Fin n => hrat) hcont
  apply hdense.mono
  rintro _ ⟨q, rfl⟩
  refine ⟨∑ j, algebraMap ℚ F (q j) * b.gen ^ (j : ℕ), ?_⟩
  funext i
  simp [eval, A, z, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.map_apply, mul_comm]

/-- The scalar that makes the two compact places negative and selects the
desired sign of the split two-dimensional form can be chosen nonzero. -/
theorem exists_with_prescribed_signs {n : ℕ}
    (σ : Fin (n + 1) → F →ₐ[ℚ] ℝ) (hinj : Function.Injective σ) (s : Fin (n + 1) → Bool) :
    ∃ t : F, t ≠ 0 ∧ ∀ i, if s i then 0 < σ i t else σ i t < 0 := by
  let I (i : Fin (n + 1)) : Set (Fin (n + 1) → ℝ) := {x | if s i then 0 < x i else x i < 0}
  have hI (i : Fin (n + 1)) : IsOpen (I i) := by
    cases h : s i <;> simp only [I, h, Bool.false_eq_true, ↓reduceIte]
    · exact isOpen_lt (continuous_apply i) continuous_const
    · exact isOpen_lt continuous_const (continuous_apply i)
  have hOpen : IsOpen (⋂ i, I i) := isOpen_iInter_of_finite hI
  have hne : (⋂ i, I i).Nonempty := by
    refine ⟨fun i => if s i then 1 else -1, ?_⟩
    rw [Set.mem_iInter]
    intro i
    cases h : s i <;> norm_num [I, h]
  obtain ⟨t, ht⟩ := (dense_values_of_real_embeddings σ hinj).exists_mem_open hOpen hne
  rw [Set.mem_iInter] at ht
  refine ⟨t, ?_, ht⟩
  intro hzero
  have h := ht 0
  cases hs : s 0 <;> simp [I, hs, hzero] at h

end Mumford.RealEmbeddings
