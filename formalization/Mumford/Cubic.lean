import Mathlib

/-!
# Global first jets in the compact cubic model

This is the coefficient calculation in the proof of Lemma 2.2, in the
paragraph headed "Global jets". The paper establishes the degree bounds
and the identification with the filtered intersection-cohomology group.
Here the degree bounds are represented by ten scalar coefficients.
-/

namespace Mumford.Cubic

/-- Coefficients of the odd double-pole numerator on the chart e = 1. -/
structure OddNumerator (K : Type*) where
  a0 : K
  a1 : K
  a2 : K
  b0 : K
  b1 : K
  b2 : K
  c0 : K
  c1 : K
  d0 : K
  d1 : K

namespace OddNumerator

noncomputable section

variable {K : Type*} [Field K]

/-- The four coefficient polynomials, in the variable h. -/
def A (N : OddNumerator K) : Polynomial K :=
  Polynomial.C N.a0 + Polynomial.C N.a1 * Polynomial.X +
    Polynomial.C N.a2 * Polynomial.X ^ 2

def B (N : OddNumerator K) : Polynomial K :=
  Polynomial.C N.b0 + Polynomial.C N.b1 * Polynomial.X +
    Polynomial.C N.b2 * Polynomial.X ^ 2

def C (N : OddNumerator K) : Polynomial K :=
  Polynomial.C N.c0 + Polynomial.C N.c1 * Polynomial.X

def D (N : OddNumerator K) : Polynomial K :=
  Polynomial.C N.d0 + Polynomial.C N.d1 * Polynomial.X

/-- The numerator A(h) + x B(h) + b C(h) + f D(h), as a polynomial in h. -/
def numerator (N : OddNumerator K) (x b f : K) : Polynomial K :=
  N.A + Polynomial.C x * N.B + Polynomial.C b * N.C + Polynomial.C f * N.D

/-- The value and the four partial derivatives in h, x, b, f. -/
def firstJet (N : OddNumerator K) (h x b f : K) : Fin 5 → K :=
  ![(N.numerator x b f).eval h, (N.numerator x b f).derivative.eval h,
    N.B.eval h, N.C.eval h, N.D.eval h]

/-- The degree-bounded numerator is determined by its first jets at o₀ and o₁. -/
theorem coefficients_eq_zero_of_jets (N : OddNumerator K) {h₁ : K} (h₁_ne : h₁ ≠ 0)
    (h₀ : N.firstJet 0 0 0 0 = 0) (h₁jet : N.firstJet h₁ 1 0 (-1) = 0) :
    N.a0 = 0 ∧ N.a1 = 0 ∧ N.a2 = 0 ∧ N.b0 = 0 ∧ N.b1 = 0 ∧ N.b2 = 0 ∧
      N.c0 = 0 ∧ N.c1 = 0 ∧ N.d0 = 0 ∧ N.d1 = 0 := by
  have ha0 : N.a0 = 0 := by
    simpa [firstJet, numerator, A] using congrFun h₀ 0
  have ha1 : N.a1 = 0 := by
    simpa [firstJet, numerator, A, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_pow] using congrFun h₀ 1
  have hb0 : N.b0 = 0 := by
    simpa [firstJet, B] using congrFun h₀ 2
  have hc0 : N.c0 = 0 := by
    simpa [firstJet, C] using congrFun h₀ 3
  have hd0 : N.d0 = 0 := by
    simpa [firstJet, D] using congrFun h₀ 4
  have hc1h : N.c1 * h₁ = 0 := by
    simpa [firstJet, C, hc0] using congrFun h₁jet 3
  have hd1h : N.d1 * h₁ = 0 := by
    simpa [firstJet, D, hd0] using congrFun h₁jet 4
  have hc1 : N.c1 = 0 := (mul_eq_zero.mp hc1h).resolve_right h₁_ne
  have hd1 : N.d1 = 0 := (mul_eq_zero.mp hd1h).resolve_right h₁_ne
  have hB : N.B.eval h₁ = 0 := by
    simpa [firstJet] using congrFun h₁jet 2
  have ha2h : N.a2 * h₁ ^ 2 = 0 := by
    simpa [firstJet, numerator, A, C, D, hB, ha0, ha1, hc0, hc1, hd0, hd1]
      using congrFun h₁jet 0
  have ha2 : N.a2 = 0 := (mul_eq_zero.mp ha2h).resolve_right (pow_ne_zero _ h₁_ne)
  have hb_val : N.b1 * h₁ + N.b2 * h₁ ^ 2 = 0 := by
    simpa [B, hb0] using hB
  have hb_deriv : N.b1 + N.b2 * (2 * h₁) = 0 := by
    simpa [firstJet, numerator, A, B, C, D, ha0, ha1, ha2, hb0, hc0, hc1, hd0, hd1,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_sq]
      using congrFun h₁jet 1
  have hb2h : N.b2 * h₁ ^ 2 = 0 := by
    linear_combination h₁ * hb_deriv - hb_val
  have hb2 : N.b2 = 0 := (mul_eq_zero.mp hb2h).resolve_right (pow_ne_zero _ h₁_ne)
  have hb1 : N.b1 = 0 := by simpa [hb2] using hb_deriv
  exact ⟨ha0, ha1, ha2, hb0, hb1, hb2, hc0, hc1, hd0, hd1⟩

theorem numerator_eq_zero_of_jets (N : OddNumerator K) {h₁ : K} (h₁_ne : h₁ ≠ 0)
    (h₀ : N.firstJet 0 0 0 0 = 0) (h₁jet : N.firstJet h₁ 1 0 (-1) = 0) (x b f : K) :
    N.numerator x b f = 0 := by
  obtain ⟨ha0, ha1, ha2, hb0, hb1, hb2, hc0, hc1, hd0, hd1⟩ :=
    N.coefficients_eq_zero_of_jets h₁_ne h₀ h₁jet
  simp [numerator, A, B, C, D, ha0, ha1, ha2, hb0, hb1, hb2, hc0, hc1, hd0, hd1]

end

end OddNumerator

/-- Spectrum of pqr + p⁴ + q⁴ + r⁴, in units of one quarter.
This is the spectrum cited in the manuscript. The convolution is checked below. -/
def cornerSpectrum : List Nat :=
  [4, 8, 5, 6, 7, 5, 6, 7, 5, 6, 7]

/-- Thom--Sebastiani addition of the spectra of the corner polynomial, t⁴, and z². -/
def sumSpectrum : List Nat :=
  cornerSpectrum.flatMap fun a => [1, 2, 3].map fun b => a + b + 2

theorem sumSpectrum_multiplicities :
    (List.range 14).map (fun k => sumSpectrum.count k) =
      [0, 0, 0, 0, 0, 0, 0, 1, 4, 7, 9, 7, 4, 1] ∧
    (∀ x ∈ sumSpectrum, 7 ≤ x ∧ x ≤ 13) ∧ sumSpectrum.length = 33 := by
  refine ⟨by decide, ?_, by decide⟩
  intro x hx
  simp [sumSpectrum, cornerSpectrum] at hx
  omega

end Mumford.Cubic
