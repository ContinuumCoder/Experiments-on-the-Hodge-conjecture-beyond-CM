import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Complex.Basic

/-! A comparison scaling a period pairing cannot reverse its sign
when each side has a negative subspace of more than half dimension. -/

namespace MumfordUpstream.PeriodPairingTransport

open Module

variable {A B : Type*} [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]

theorem scale_pos_of_negative_dimensions (qA : A → ℝ) (qB : B → ℝ)
    (NA : Submodule ℂ A) (NB : Submodule ℂ B)
    (hSize : finrank ℂ B < finrank ℂ NA + finrank ℂ NB)
    (hA : ∀ u ∈ NA, u ≠ 0 → qA u < 0) (hB : ∀ u ∈ NB, u ≠ 0 → qB u < 0)
    (e : A ≃ₗ[ℂ] B) (r : ℝ) (hr : r ≠ 0)
    (hCompare : ∀ u, qB (e u) = r * qA u) : 0 < r := by
  by_contra! hn
  have hNeg : r < 0 := lt_of_le_of_ne hn hr
  let N := NA.map e.toLinearMap
  have hDisjoint : Disjoint N NB := by
    rw [Submodule.disjoint_def]
    intro v hv hw
    obtain ⟨u, hu, rfl⟩ := hv
    by_contra hne
    have hu₀ : u ≠ 0 := by
      intro hz
      exact hne (by rw [hz, map_zero])
    have h₁ := hB (e u) hw hne
    have h₂ : 0 < qB (e u) := by
      rw [hCompare]
      exact mul_pos_of_neg_of_neg hNeg (hA u hu hu₀)
    exact (not_lt_of_gt h₂) h₁
  have hdim : finrank ℂ N = finrank ℂ NA :=
    (NA.equivMapOfInjective e.toLinearMap e.injective).finrank_eq.symm
  have hSum := Submodule.finrank_sup_add_finrank_inf_eq N NB
  rw [hDisjoint.eq_bot, finrank_bot, add_zero, hdim] at hSum
  exact (not_le_of_gt hSize) (hSum ▸ Submodule.finrank_le (N ⊔ NB))

#print axioms scale_pos_of_negative_dimensions

end MumfordUpstream.PeriodPairingTransport
