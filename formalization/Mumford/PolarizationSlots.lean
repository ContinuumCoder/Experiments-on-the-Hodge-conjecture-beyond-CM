import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic

/-! # Polarization on opposite field embeddings

The pairing on the auxiliary sixfold and the two elliptic factors respects
the involution of the endomorphism field. Consequently only conjugate
eigenspaces can pair. Nondegeneracy then restricts to each such pair.
-/

namespace Mumford.PolarizationSlots

variable {L K V I : Type*} [Field L] [Field K] [AddCommGroup V] [Module K V]

/-- If multiplication in one argument is adjoint to its conjugate in the
other argument, nonconjugate eigenspaces are orthogonal. -/
theorem orthogonal_of_nonconjugate_embeddings
    (B : V →ₗ[K] V →ₗ[K] K) (ρ : L → Module.End K V) (c : L → L)
    (adjoint : ∀ a x y, B (ρ a x) y = B x (ρ (c a) y))
    (σ τ : L →+* K) (x y : V)
    (hx : ∀ a, ρ a x = σ a • x) (hy : ∀ a, ρ a y = τ a • y)
    (h : ∃ a, σ a ≠ τ (c a)) : B x y = 0 := by
  obtain ⟨a, ha⟩ := h
  have he := adjoint a x y
  rw [hx a, hy (c a), map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at he
  have hz : (σ a - τ (c a)) * B x y = 0 := by rw [sub_mul, he, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ha)

variable [Fintype I]

/-- A nondegenerate polarization stays nondegenerate on a given pair of
conjugate labels. The decomposition hypothesis is the eigenspace splitting
of the auxiliary representation. -/
theorem nondegenerate_on_conjugate_embedding
    (B : V →ₗ[K] V →ₗ[K] K) (ρ : L → Module.End K V) (c : L → L)
    (adjoint : ∀ a x y, B (ρ a x) y = B x (ρ (c a) y))
    (nondegenerate : ∀ x, (∀ y, B x y = 0) → x = 0)
    (σ : L →+* K) (τ : I → L →+* K) (j : I)
    (separate : ∀ i ≠ j, ∃ a, σ a ≠ τ i (c a))
    (decomposition : ∀ y : V, ∃ y_i : I → V, y = ∑ i, y_i i ∧
      ∀ i a, ρ a (y_i i) = τ i a • y_i i)
    (x : V) (hx : ∀ a, ρ a x = σ a • x)
    (hxj : ∀ y : V, (∀ a, ρ a y = τ j a • y) → B x y = 0) : x = 0 := by
  classical
  apply nondegenerate x
  intro y
  obtain ⟨y_i, rfl, hy⟩ := decomposition y
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : i = j
  · subst i
    exact hxj _ (hy j)
  · exact orthogonal_of_nonconjugate_embeddings B ρ c adjoint σ (τ i)
      x (y_i i) hx (hy i) (separate i h)

end Mumford.PolarizationSlots
