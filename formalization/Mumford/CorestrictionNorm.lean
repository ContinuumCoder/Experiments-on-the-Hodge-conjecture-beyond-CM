import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic

/-! # The norm obstruction for a split quaternion corestriction

On the tensor of the conjugate two-dimensional modules, quaternion
conjugation acts by a semilinear operator whose square is multiplication
by the norm of the cyclic-algebra parameter. A split corestriction gives
a rational matrix algebra acting on this tensor module and commuting with
the operator. Matrix units then exhibit a stable line, on which the square
of the operator is the norm of a scalar. This is the norm implication used
in §3. Identification of the matrix action with the native corestriction
of the specified quaternion algebra is a separate construction.
-/

namespace Mumford.CorestrictionNorm

open Matrix Module

section MatrixAction

variable {S K V ι : Type*} [Semiring S] [Field K] [AddCommGroup V] [Module K V]
  [Nontrivial V] [Fintype ι] [DecidableEq ι]

/-- Matrix units of any unital action on a space of the standard dimension
give a nonzero vector whose diagonal matrix unit has one-dimensional image.
Every vector fixed by that matrix unit is a multiple of this vector. -/
theorem exists_matrixUnit_line (ρ : Matrix ι ι S →+* Module.End K V)
    (i₀ : ι) (hV : Module.finrank K V = Fintype.card ι) :
    ∃ w : V, w ≠ 0 ∧ ρ (Matrix.single i₀ i₀ 1) w = w ∧
      ∀ y : V, ρ (Matrix.single i₀ i₀ 1) y = y → ∃ a : K, y = a • w := by
  let E (i j : ι) := ρ (Matrix.single i j 1)
  have E_mul (i j l m : ι) : E i j * E l m = if j = l then E i m else 0 := by
    by_cases h : j = l
    · subst l
      simp [E, ← map_mul, Matrix.single_mul_single_same]
    · simp [E, ← map_mul, h]
  have hE : E i₀ i₀ ≠ 0 := by
    intro hzero
    have hdiag (i : ι) : E i i = 0 := by
      calc
        E i i = E i i₀ * E i₀ i₀ * E i₀ i := by simp [E_mul]
        _ = 0 := by rw [hzero, mul_zero, zero_mul]
    have hone : (1 : Module.End K V) = 0 := by
      calc
        1 = ρ (∑ i, Matrix.single i i 1) := by rw [Matrix.sum_single_one, map_one]
        _ = 0 := by simpa [map_sum] using Finset.sum_eq_zero (fun i _ => hdiag i)
    exact one_ne_zero hone
  obtain ⟨x, hx⟩ : ∃ x, E i₀ i₀ x ≠ 0 := by
    by_contra! h
    exact hE (LinearMap.ext h)
  let w := E i₀ i₀ x
  have hw : E i₀ i₀ w = w := by
    change (E i₀ i₀ * E i₀ i₀) x = w
    rw [E_mul, ite_eq_left rfl]
  let v (i : ι) := E i i₀ w
  have hv (i j : ι) : E i₀ j (v i) = if j = i then w else 0 := by
    change (E i₀ j * E i i₀) w = _
    rw [E_mul]
    split <;> simp [*]
  have hl : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have h := congrArg (fun z => E i₀ j z) ha
    simp only [map_sum, map_smul, map_zero, hv, smul_ite, smul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    exact (smul_eq_zero.mp h).resolve_right hx
  let : Nonempty ι := ⟨i₀⟩
  let basis := basisOfLinearIndependentOfCardEqFinrank hl hV.symm
  have hBasis (i : ι) : basis i = v i := by simp [basis]
  refine ⟨w, hx, hw, ?_⟩
  intro y hy
  refine ⟨basis.repr y i₀, ?_⟩
  calc
    y = E i₀ i₀ y := hy.symm
    _ = E i₀ i₀ (∑ i, basis.repr y i • basis i) :=
      congrArg (E i₀ i₀) (basis.sum_repr y).symm
    _ = _ := by
      simp only [map_sum, map_smul, hBasis, hv, smul_ite, smul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end MatrixAction

section Quadratic

variable {k K V ι : Type*} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
  [IsGalois k K] [AddCommGroup V] [Module K V] [Nontrivial V] [Fintype ι] [DecidableEq ι]

theorem norm_eq_mul_conjugate (g : K ≃ₐ[k] K) (hg : g ≠ 1)
    (hK : Module.finrank k K = 2) (a : K) :
    algebraMap k K (Algebra.norm k a) = g a * a := by
  classical
  have hcard : Fintype.card (K ≃ₐ[k] K) = 2 := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank k K, hK]
  have hg' : (1 : K ≃ₐ[k] K) ≠ g := Ne.symm hg
  have huniv : (Finset.univ : Finset (K ≃ₐ[k] K)) = {g, 1} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, hcard, Finset.card_insert_of_notMem, Finset.card_singleton]
    simpa using hg
  rw [Algebra.norm_eq_prod_automorphisms, huniv,
    Finset.prod_insert (by simpa using hg), Finset.prod_singleton]
  rfl

/-- If a semilinear operator commuting with a split matrix action squares
to a ground-field scalar, that scalar is a norm from the quadratic field. -/
theorem norm_of_split_matrix_action
    (g : K ≃ₐ[k] K) (hg : g ≠ 1) (hK : Module.finrank k K = 2)
    (ι₀ : ι) (hV : Module.finrank K V = Fintype.card ι)
    (J : V →ₛₗ[g.toRingHom] V) (ρ : Matrix ι ι k →+* Module.End K V)
    (commute : ∀ (M : Matrix ι ι k) (v : V), J (ρ M v) = ρ M (J v))
    (u : k) (hu : u ≠ 0) (hJ : ∀ v : V, J (J v) = algebraMap k K u • v) :
    ∃ a : K, a ≠ 0 ∧ Algebra.norm k a = u := by
  obtain ⟨w, hw, hwfixed, hline⟩ := exists_matrixUnit_line ρ ι₀ hV
  have hJfixed : ρ (Matrix.single ι₀ ι₀ 1) (J w) = J w := by
    rw [← commute, hwfixed]
  obtain ⟨a, ha⟩ := hline (J w) hJfixed
  have hnorm : algebraMap k K u = g a * a := by
    apply (smul_left_injective K hw)
    calc
      algebraMap k K u • w = J (J w) := (hJ w).symm
      _ = J (a • w) := congrArg J ha
      _ = (g a * a) • w := by rw [map_smulₛₗ, ha, smul_smul]; rfl
  have hNorm : Algebra.norm k a = u := (algebraMap k K).injective <|
    (norm_eq_mul_conjugate g hg hK a).trans hnorm.symm
  refine ⟨a, ?_, hNorm⟩
  intro hzero
  exact hu (hNorm.symm.trans (by simp [hzero]))

end Quadratic

end Mumford.CorestrictionNorm
