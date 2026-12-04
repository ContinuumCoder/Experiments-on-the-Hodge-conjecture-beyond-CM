import MumfordUpstream.CyclicEisensteinFiniteDifferentialRank
import MumfordUpstream.CyclicPeriodReciprocalRegularNumerators
import Mumford.CyclicPeriodHolomorphicDifferentials

/-! The regular primitive eigendifferentials on the two actual Eisenstein
charts have the expected one- and five-dimensional normalizations. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.CyclicEisensteinAffineNormalization
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable (p : IncidenceIndex → ℂ)
variable [Fact (Irreducible (coverPolynomial .eisenstein p))]

private abbrev F := (eisensteinAffineToField p).restrictScalars ℂ
private abbrev G := reciprocalOpenToField .eisenstein p
private abbrev A := EisensteinAffineRing p
private abbrev B := ReciprocalOpenRing .eisenstein p
private abbrev K := RatFunc ℂ
private abbrev R := ℂ[X]
private abbrev E := CurveField .eisenstein p

/-- Every inverse-character meromorphic form regular on the two actual
Eisenstein charts is a complex multiple of `dt/y`. -/
theorem eisensteinCompactChartInverseEigenDifferential_isScalar
    (hp : Function.Injective p)
    (ζ : K) (hζ : IsPrimitiveRoot ζ 6)
    (ωfin : Ω[A p⁄ℂ]) (ωrec : Ω[B p⁄ℂ]) (w : CurveDifferential .eisenstein p)
    (hfin : kaehlerChartPullback (F p) ωfin = w)
    (hrec : kaehlerChartPullback (G p) ωrec = w)
    (hdeck : deckDifferential .eisenstein p ζ hζ.pow_eq_one w =
      (algebraMap K (E p) (ζ ^ 5)) • w) :
    ∃ a : ℂ, w = a • firstDifferential .eisenstein p := by
  obtain ⟨f, hf, -⟩ := normalizedDifferential_of_deck_eigen .eisenstein p ζ hζ
    1 (by decide) (by decide) w hdeck
  obtain ⟨q, hq⟩ := eisensteinFiniteFirstNumerator_polynomial p hp ωfin f (hfin.trans hf)
  have hr := hrec.trans hf
  rw [← hq] at hr
  obtain ⟨c, hc⟩ := reciprocalRegularFirstNumerator_constant .eisenstein p ωrec q hr
  apply (chartRegularFirst_iff .eisenstein p hp w).mp
  exact ⟨f, hf, by rw [← hq, hc]; exact regular_firstConstantCoefficient .eisenstein p hp c⟩

/-- Every opposite-character meromorphic form regular on the two actual
Eisenstein charts belongs to the span of the five displayed opposite forms. -/
theorem eisensteinCompactChartOppositeEigenDifferential_isSum
    (hp : Function.Injective p)
    (ζ : K) (hζ : IsPrimitiveRoot ζ 6)
    (ωfin : Ω[A p⁄ℂ]) (ωrec : Ω[B p⁄ℂ]) (w : CurveDifferential .eisenstein p)
    (hfin : kaehlerChartPullback (F p) ωfin = w)
    (hrec : kaehlerChartPullback (G p) ωrec = w)
    (hdeck : deckDifferential .eisenstein p ζ hζ.pow_eq_one w =
      (algebraMap K (E p) ζ) • w) :
    ∃ a : Fin 5 → ℂ, w = ∑ j : Fin 5, a j • oppositeDifferential .eisenstein p j := by
  obtain ⟨f, hf, -⟩ := normalizedDifferential_of_deck_eigen .eisenstein p ζ hζ
    5 (by decide) (by decide) w
    (by simpa only [CoverType.coverDegree, Nat.reduceSub, pow_one] using hdeck)
  obtain ⟨q, hq⟩ := eisensteinFiniteOppositeNumerator_polynomial p hp ωfin f (hfin.trans hf)
  change algebraMap R K (q * firstBranchPolynomial p) = f at hq
  have hFactor : oppositeBranchFactor .eisenstein p = firstBranchPolynomial p := by
    simp [oppositeBranchFactor, CoverType.firstExponent]
  have hr := hrec.trans hf
  rw [← hq, ← hFactor] at hr
  have hdegree := reciprocalRegularOppositeNumerator_degree_le_four .eisenstein p ωrec q hr
  apply (chartRegularOpposite_iff_sum .eisenstein p hp w).mp
  refine ⟨f, hf, ?_⟩
  rw [← hq, ← hFactor]
  exact regular_oppositePolynomialCoefficient .eisenstein p hp q hdegree

#print axioms eisensteinCompactChartInverseEigenDifferential_isScalar
#print axioms eisensteinCompactChartOppositeEigenDifferential_isSum

end

end MumfordUpstream.CyclicPeriodCompactCurve
