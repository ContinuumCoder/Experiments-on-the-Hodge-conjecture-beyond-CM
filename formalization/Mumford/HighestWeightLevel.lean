import Mathlib.Tactic

/-! # Highest weights and the effective twist in §6

On the active factor, a symmetric power of degree `m` has the signed
weights `m - 2*k`. A transitive action on the three labels places a
largest highest weight on the active factor.
-/

namespace Mumford.HighestWeightLevel

def maximum (a : Fin 3 → ℕ) : ℕ := max (a 0) (max (a 1) (a 2))

theorem le_maximum (a : Fin 3 → ℕ) (i : Fin 3) : a i ≤ maximum a := by
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem maximum_attained (a : Fin 3 → ℕ) : ∃ i, a i = maximum a := by
  unfold maximum
  rcases le_total (a 0) (max (a 1) (a 2)) with h | h
  · rw [max_eq_right h]
    rcases le_total (a 1) (a 2) with h | h
    · exact ⟨2, (max_eq_right h).symm⟩
    · exact ⟨1, (max_eq_left h).symm⟩
  · exact ⟨0, (max_eq_left h).symm⟩

def activeWeights (a : Fin 3 → ℕ) (S : Set (Equiv.Perm (Fin 3))) : Set ℤ :=
  {w | ∃ σ ∈ S, ∃ k : Fin (a (σ 0) + 1), w = (a (σ 0) : ℤ) - 2 * k.val}

theorem activeWeights_abs_le (a : Fin 3 → ℕ) (S : Set (Equiv.Perm (Fin 3)))
    {w : ℤ} (hw : w ∈ activeWeights a S) : |w| ≤ (maximum a : ℤ) := by
  obtain ⟨σ, _, k, rfl⟩ := hw
  have h := le_maximum a (σ 0)
  have hk := k.isLt
  rw [abs_le]
  omega

theorem maximum_mem_activeWeights (a : Fin 3 → ℕ) (S : Set (Equiv.Perm (Fin 3)))
    (htrans : ∀ i, ∃ σ ∈ S, σ 0 = i) : (maximum a : ℤ) ∈ activeWeights a S := by
  obtain ⟨i, hi⟩ := maximum_attained a
  obtain ⟨σ, hσ, he⟩ := htrans i
  exact ⟨σ, hσ, 0, by simp [he, hi]⟩

/-- All three labels can be realized in the largest highest weight degree.
Each difference is even, so it is exactly the number of determinant
pairs needed to increase the individual tensor degree. -/
theorem determinant_pair_counts (a : Fin 3 → ℕ) (j : ℕ)
    (hbound : ∀ i, a i ≤ j) (hparity : ∀ i, a i % 2 = j % 2) :
    j = maximum a + 2 * ((j - maximum a) / 2) ∧
    ∀ i, maximum a = a i + 2 * ((maximum a - a i) / 2) := by
  obtain ⟨i, hi⟩ := maximum_attained a
  rw [← hi]
  refine ⟨by have h := hbound i; have hp := hparity i; omega, ?_⟩
  intro k
  have h := le_maximum a k
  have hp := hparity i
  have hq := hparity k
  rw [← hi] at h
  omega

/-- If `r` is the effective Tate twist, twice `r` can be at most the
difference between the weight and the attained Hodge level. The maximal
twist makes the new weight equal that level. -/
theorem maximal_effective_twist (a : Fin 3 → ℕ) (S : Set (Equiv.Perm (Fin 3))) (j : ℕ)
    (htrans : ∀ i, ∃ σ ∈ S, σ 0 = i) (hbound : ∀ i, a i ≤ j) (hparity : ∀ i, a i % 2 = j % 2) :
    let r₀ := (j - maximum a) / 2
    j = maximum a + 2 * r₀ ∧
    ∀ r : ℕ, (∀ w ∈ activeWeights a S, |w| + (2 * r : ℕ) ≤ (j : ℤ)) ↔ r ≤ r₀ := by
  intro r₀
  have hj := (determinant_pair_counts a j hbound hparity).1
  refine ⟨hj, fun r => ⟨?_, ?_⟩⟩
  · intro h
    have hw := h (maximum a : ℤ) (maximum_mem_activeWeights a S htrans)
    rw [abs_of_nonneg (Int.natCast_nonneg _)] at hw
    change j = maximum a + 2 * r₀ at hj
    omega
  · intro hr w hw
    have hb := activeWeights_abs_le a S hw
    change j = maximum a + 2 * r₀ at hj
    omega

#print axioms maximal_effective_twist

end Mumford.HighestWeightLevel
