import MumfordUpstream.NewtonNormalizedDerivativeLimits

/-! Uniform bounds for a finite family of coefficient rows. -/

namespace Mumford.Cubic

open Filter MvPolynomial
open scoped Topology

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Convergence of finitely many coefficients bounds their polynomial
row by a multiple of the monomial scale. -/
theorem eventually_newtonRow_norm_le
    (S : MvPolynomial ι ℂ) (a : ℕ → (ι →₀ ℕ) → ℂ) (a₀ : (ι →₀ ℕ) → ℂ)
    (ha : ∀ d : S.support, Tendsto (fun n => a n d) atTop (𝓝 (a₀ d)))
    (x : ℕ → ι → ℂ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      ‖∑ d ∈ S.support, a n d * monomialValue (x n) d‖ ≤ B * monomialScale S (x n) := by
  classical
  let b (d : ι →₀ ℕ) := ‖a₀ d‖ + 1
  let B := ∑ d ∈ S.support, b d
  have hB : 0 ≤ B := Finset.sum_nonneg fun d _ => by dsimp [b]; positivity
  have he (d : S.support) : ∀ᶠ n in atTop, ‖a n d‖ ≤ b d :=
    (((ha d).norm.eventually (Iio_mem_nhds (lt_add_one ‖a₀ d‖))).mono fun _ h => h.le)
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_all.mpr he] with n hn
  calc
    _ ≤ ∑ d ∈ S.support, ‖a n d * monomialValue (x n) d‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ S.support, B * ‖monomialValue (x n) d‖ := by
      apply Finset.sum_le_sum
      intro d hd
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (hn ⟨d,hd⟩).trans (Finset.single_le_sum (f := b) (fun e _ => by dsimp [b]; positivity) hd)
    _ = B * monomialScale S (x n) := by rw [monomialScale,Finset.mul_sum]

#print axioms eventually_newtonRow_norm_le

end
end Mumford.Cubic
