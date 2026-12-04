import Mumford.CubicNewtonVertices

/-! The reference polynomial meets the same Newton hypotheses as the
actual corrected finite equations. -/

namespace Mumford.Cubic

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- The polynomial used in the spectrum computation. -/
def referenceNewtonPolynomial (K : Type*) [Field K] : MvPolynomial NewtonVariable K :=
  normalizedLocalPolynomial 1 1 (fun _ => Polynomial.X ^ 4)

private theorem fourthPower_derivative_zero {x : K}
    (h : (Polynomial.derivative (Polynomial.X ^ 4 : Polynomial K)).eval x = 0) : x = 0 := by
  norm_num [Polynomial.derivative_X_pow] at h
  exact h

theorem referenceQuarticFaceTests : QuarticFaceTests (1 : K) (fun _ => Polynomial.X ^ 4) := by
  refine ⟨one_ne_zero, ?_, ?_, ?_, ?_⟩
  · intro a
    simp
  · intro a
    simp [Polynomial.coeff_X_pow]
  · intro a u hu
    rw [fourthPower_derivative_zero hu]
    simp
  · intro a u v hu hv
    rw [fourthPower_derivative_zero hu, fourthPower_derivative_zero hv]
    simp

theorem referenceNewtonPolynomial_support_minimum (w : NewtonVariable → ℝ) (hpos : ∀ i, 0 < w i) :
    (∀ d ∈ (referenceNewtonPolynomial K).support, newtonMinimum w ≤ Finsupp.weight w d) ∧
      ∃ d ∈ (referenceNewtonPolynomial K).support, Finsupp.weight w d = newtonMinimum w := by
  have h0 (d : NewtonVariable →₀ ℕ) : d ∈ (0 : MvPolynomial NewtonVariable K).support → d .z = 0 ∧ 5 ≤ ∑ i, d i := by
    simp
  simpa [referenceNewtonPolynomial] using
    normalized_with_remainder_support_minimum hpos (1 : K) 1 _ one_ne_zero referenceQuarticFaceTests 0 h0

#print axioms referenceQuarticFaceTests
#print axioms referenceNewtonPolynomial_support_minimum

end

end Mumford.Cubic
