import OAI.AlgebraicGeometry.ComplexMultiplication.ScalarDescent

/-!
# Rational tensors fixed by scalar conjugation

This is the coefficient step for the cubic-weight sum in Example 4.1.
The actual tensor to which it is applied must be shown separately to be
fixed under coefficient conjugation in Betti cohomology.
-/

namespace Mumford

open OAI.AlgebraicGeometry.ComplexMultiplication.ScalarDescent.CM
open scoped TensorProduct

/-- Over a finite Galois extension of `ℚ`, scalar conjugation fixes exactly
the tensors obtained from the rational vector space by scalar extension. -/
theorem fixed_coefficient_tensor_iff (K V : Type*) [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] [IsGalois ℚ K] [AddCommGroup V] [Module ℚ V]
    (z : K ⊗[ℚ] V) :
    (∀ g : K ≃ₐ[ℚ] K, scalarConjugate ℚ K V g z = z) ↔ ∃ v : V, z = (1 : K) ⊗ₜ[ℚ] v := by
  constructor
  · intro hz
    let d : ℚ := Fintype.card (K ≃ₐ[ℚ] K)
    have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have htrace : (1 : K) ⊗ₜ[ℚ] scalarTrace ℚ K V z = d • z := by
      rw [scalarTrace_eq_sum_conjugates]
      simp only [hz, Finset.sum_const, Finset.card_univ, d, Nat.cast_smul_eq_nsmul]
    refine ⟨d⁻¹ • scalarTrace ℚ K V z, ?_⟩
    rw [TensorProduct.tmul_smul, htrace, smul_smul, inv_mul_cancel₀ hd, one_smul]
  · rintro ⟨v, rfl⟩ g
    simp

#print axioms fixed_coefficient_tensor_iff

/-- A weighted sum is rational when its coefficients and the cohomology
tensors are permuted in the same way by the actual scalar conjugations. -/
theorem weighted_coefficient_sum_descends (K V ι : Type*) [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] [IsGalois ℚ K] [AddCommGroup V] [Module ℚ V] [Fintype ι]
    (w : ι → K) (P : ι → K ⊗[ℚ] V) (perm : (K ≃ₐ[ℚ] K) → Equiv.Perm ι)
    (hweight : ∀ g i, g (w i) = w (perm g i))
    (hclass : ∀ g i, scalarConjugate ℚ K V g (P i) = P (perm g i)) :
    ∃ v : V, (∑ i, w i • P i) = (1 : K) ⊗ₜ[ℚ] v := by
  apply (fixed_coefficient_tensor_iff K V _).1
  intro g
  simp only [map_sum, scalarConjugate_smul, hweight, hclass]
  exact Equiv.sum_comp (perm g) (fun i => w i • P i)

#print axioms weighted_coefficient_sum_descends

end Mumford
