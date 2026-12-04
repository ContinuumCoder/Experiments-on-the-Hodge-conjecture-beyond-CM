import MumfordUpstream.CyclicGaussianFiniteDifferentialRank
import MumfordUpstream.CyclicPeriodReciprocalRegularNumerators
import Mumford.CyclicPeriodHolomorphicDifferentials

/-! The two primitive Gaussian meromorphic eigenspaces regular on the
actual finite and reciprocal charts have their expected bounds. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.CyclicGaussianAffineNormalization
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable [Fact (Irreducible (coverPolynomial .gaussian p))]

private abbrev F := (affineToField p).restrictScalars ℂ
private abbrev G := reciprocalOpenToField .gaussian p
private abbrev A := GaussianAffineRing p
private abbrev B := ReciprocalOpenRing .gaussian p
private abbrev K := RatFunc ℂ
private abbrev R := ℂ[X]
private abbrev E := CurveField .gaussian p
include hp

/-- On the actual two Gaussian charts, the requirement of regularity
bounds the degree of the normalized numerator. -/
theorem gaussianCompactChartDifferential_polynomialBound (k : Fin 4) (hk : 0 < k.val)
    (ωfin : Ω[A p⁄ℂ]) (ωrec : Ω[B p⁄ℂ]) (f : K)
    (hfin : kaehlerChartPullback (F p) ωfin = normalizedDifferential .gaussian p k f)
    (hrec : kaehlerChartPullback (G p) ωrec = normalizedDifferential .gaussian p k f) :
    ∃ q : R, algebraMap R K q = f ∧ q.natDegree ≤ 2 * k.val - 2 := by
  obtain ⟨q, hq⟩ := gaussianFiniteNormalizedDifferential_polynomial p hp k ωfin f hfin
  rw [← hq] at hrec
  exact ⟨q, hq, reciprocalRegularNumerator_natDegree_le .gaussian p ωrec q hk hrec⟩

/-- Every inverse-character meromorphic form regular on the two actual
Gaussian charts is a complex multiple of (dt/y). -/
theorem gaussianCompactChartInverseEigenDifferential_isScalar
    (ζ : K) (hζ : IsPrimitiveRoot ζ 4)
    (ωfin : Ω[A p⁄ℂ]) (ωrec : Ω[B p⁄ℂ]) (w : CurveDifferential .gaussian p)
    (hfin : kaehlerChartPullback (F p) ωfin = w)
    (hrec : kaehlerChartPullback (G p) ωrec = w)
    (hdeck : deckDifferential .gaussian p ζ hζ.pow_eq_one w =
      (algebraMap K (E p) (ζ ^ 3)) • w) :
    ∃ a : ℂ, w = a • firstDifferential .gaussian p := by
  obtain ⟨f, hf, -⟩ := normalizedDifferential_of_deck_eigen .gaussian p ζ hζ
    1 (by decide) (by decide) w hdeck
  obtain ⟨q, hq, hdegree⟩ := gaussianCompactChartDifferential_polynomialBound p hp
    (1 : Fin 4) (by decide) ωfin ωrec f (hfin.trans hf) (hrec.trans hf)
  have hc : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero
    (Nat.eq_zero_of_le_zero (show q.natDegree ≤ 0 from hdegree))
  apply (chartRegularFirst_iff .gaussian p hp w).mp
  exact ⟨f, hf, by rw [← hq, hc]; exact regular_firstConstantCoefficient .gaussian p hp _⟩

/-- Every opposite-character meromorphic form regular on the two actual
Gaussian charts is in the span of the five displayed opposite forms. -/
theorem gaussianCompactChartOppositeEigenDifferential_isSum
    (ζ : K) (hζ : IsPrimitiveRoot ζ 4)
    (ωfin : Ω[A p⁄ℂ]) (ωrec : Ω[B p⁄ℂ]) (w : CurveDifferential .gaussian p)
    (hfin : kaehlerChartPullback (F p) ωfin = w)
    (hrec : kaehlerChartPullback (G p) ωrec = w)
    (hdeck : deckDifferential .gaussian p ζ hζ.pow_eq_one w = (algebraMap K (E p) ζ) • w) :
    ∃ a : Fin 5 → ℂ, w = ∑ j : Fin 5, a j • oppositeDifferential .gaussian p j := by
  obtain ⟨f, hf, -⟩ := normalizedDifferential_of_deck_eigen .gaussian p ζ hζ
    3 (by decide) (by decide) w (by simpa only [CoverType.coverDegree, Nat.reduceSub, pow_one] using hdeck)
  obtain ⟨q, hq, hdegree⟩ := gaussianCompactChartDifferential_polynomialBound p hp
    (3 : Fin 4) (by decide) ωfin ωrec f (hfin.trans hf) (hrec.trans hf)
  apply (chartRegularOpposite_iff_sum .gaussian p hp w).mp
  refine ⟨f, hf, ?_⟩
  have hb : oppositeBranchFactor .gaussian p = 1 := by
    simp [oppositeBranchFactor, CoverType.firstExponent]
  rw [← hq]
  simpa only [hb, mul_one] using
    regular_oppositePolynomialCoefficient .gaussian p hp q (show q.natDegree ≤ 4 from hdegree)

#print axioms gaussianCompactChartDifferential_polynomialBound
#print axioms gaussianCompactChartInverseEigenDifferential_isScalar
#print axioms gaussianCompactChartOppositeEigenDifferential_isSum

end

end MumfordUpstream.CyclicPeriodCompactCurve
