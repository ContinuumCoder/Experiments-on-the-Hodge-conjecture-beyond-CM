import Mumford.Cubic
import Mumford.CubicLocalJets

/-!
# Comparison of the local quotient and the numerator's first jets

After translation to a point, membership in `(z)+m²` is equivalent to
vanishing of the value and the four partial derivatives of the numerator.
The first four variables are ordered `h,x,b,f`. The last variable
is `z`.
-/

namespace Mumford.Cubic

noncomputable section

open MvPolynomial

variable {K : Type*} [Field K]

def polynomialFirstJet (f : JetPolynomial K) : Fin 5 → K :=
  Fin.cons f.constantCoeff (fun i : Fin 4 => eval (0 : Fin 5 → K) (pderiv i.castSucc f))

theorem mem_jetVanishingIdeal_iff_polynomialFirstJet (f : JetPolynomial K) :
    f ∈ jetVanishingIdeal K ↔ polynomialFirstJet f = 0 := by
  rw [mem_jetVanishingIdeal_iff]
  constructor
  · rintro ⟨h0, h1⟩
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa [polynomialFirstJet, constantCoeff_eq] using (mem_originIdeal _).mp h0
    · simpa [polynomialFirstJet] using h1 i
  · intro h
    have h0 := congrFun h 0
    refine ⟨?_, fun i => ?_⟩
    · simpa [polynomialFirstJet, constantCoeff_eq] using h0
    · simpa [polynomialFirstJet] using congrFun h i.succ

namespace OddNumerator

/-- The polynomial numerator in the local coordinates centred at `(h,x,b,f)`. -/
def translatedPolynomial (N : OddNumerator K) (h x b f : K) : JetPolynomial K :=
  let H := MvPolynomial.C h + X 0
  let U := MvPolynomial.C x + X 1
  let B := MvPolynomial.C b + X 2
  let F := MvPolynomial.C f + X 3
  MvPolynomial.C N.a0 + MvPolynomial.C N.a1 * H + MvPolynomial.C N.a2 * H ^ 2 +
    U * (MvPolynomial.C N.b0 + MvPolynomial.C N.b1 * H + MvPolynomial.C N.b2 * H ^ 2) +
    B * (MvPolynomial.C N.c0 + MvPolynomial.C N.c1 * H) +
    F * (MvPolynomial.C N.d0 + MvPolynomial.C N.d1 * H)

theorem polynomialFirstJet_translatedPolynomial (N : OddNumerator K) (h x b f : K) :
    polynomialFirstJet (N.translatedPolynomial h x b f) = N.firstJet h x b f := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [polynomialFirstJet, translatedPolynomial, firstJet, numerator, OddNumerator.A,
      OddNumerator.B, OddNumerator.C, OddNumerator.D]
  · rw [polynomialFirstJet, Fin.cons_succ]
    fin_cases i <;>
      simp [translatedPolynomial, firstJet, numerator, OddNumerator.A, Fin.succ, Fin.castSucc,
      OddNumerator.B, OddNumerator.C, OddNumerator.D, smul_eq_mul,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_sq, map_ofNat]

theorem translatedPolynomial_mem_jetVanishingIdeal (N : OddNumerator K) (h x b f : K) :
    N.translatedPolynomial h x b f ∈ jetVanishingIdeal K ↔ N.firstJet h x b f = 0 := by
  rw [mem_jetVanishingIdeal_iff_polynomialFirstJet, polynomialFirstJet_translatedPolynomial]

theorem numerator_eq_zero_of_local_quotients (N : OddNumerator K) {h₁ : K} (h₁_ne : h₁ ≠ 0)
    (h₀ : N.translatedPolynomial 0 0 0 0 ∈ jetVanishingIdeal K)
    (h₁jet : N.translatedPolynomial h₁ 1 0 (-1) ∈ jetVanishingIdeal K) (x b f : K) :
    N.numerator x b f = 0 :=
  N.numerator_eq_zero_of_jets h₁_ne
    ((N.translatedPolynomial_mem_jetVanishingIdeal _ _ _ _).mp h₀)
    ((N.translatedPolynomial_mem_jetVanishingIdeal _ _ _ _).mp h₁jet) x b f

end OddNumerator

end

end Mumford.Cubic
