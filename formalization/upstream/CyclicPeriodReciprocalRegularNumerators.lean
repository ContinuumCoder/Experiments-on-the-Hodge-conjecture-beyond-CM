import Mumford.CyclicPeriodCoefficientBounds
import Mumford.CyclicPeriodReciprocalPolynomialBound
import MumfordUpstream.CyclicPeriodReciprocalDifferentialBound

/-! The exact degree restrictions supplied by differential regularity on
the native reciprocal chart. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open scoped KaehlerDifferential RatFunc

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable (b : CoverType) (p : IncidenceIndex → ℂ)
  [Fact (Irreducible (coverPolynomial b p))]

/-- The rational differential `f(t) dt / y^k` in the cyclic covering function field. -/
abbrev numeratorDifferential (f : ℂ[X]) (k : ℕ) : Ω[CurveField b p⁄ℂ] := by
  let r : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) f
  let a : CurveField b p := AdjoinRoot.of (coverPolynomial b p) r
  let y : CurveField b p := coveringCoordinate b p
  let c : CurveField b p := a / y ^ k
  exact c • dt b p

/-- Regularity of a native reciprocal differential bounds the degree of
its finite-chart polynomial numerator. -/
theorem reciprocalRegularNumerator_natDegree_le
    (ω : Ω[ReciprocalOpenRing b p⁄ℂ]) (f : ℂ[X]) {k : ℕ} (hk : 0 < k)
    (hω : kaehlerChartPullback (reciprocalOpenToField b p) ω =
      numeratorDifferential b p f k) : f.natDegree ≤ 2*k - 2 := by
  obtain ⟨a,ha⟩ :=
    reciprocalDifferential_coefficient_membership b p ω (algebraMap ℂ[X] (RatFunc ℂ) f) hk hω
  exact natDegree_le_of_reciprocalBase b p f (2*k - 2) a ha.symm

/-- The first-character numerator of a global differential is constant as
soon as it is polynomial on the finite chart. -/
theorem reciprocalRegularFirstNumerator_constant
    (ω : Ω[ReciprocalOpenRing b p⁄ℂ]) (f : ℂ[X])
    (hω : kaehlerChartPullback (reciprocalOpenToField b p) ω =
      numeratorDifferential b p f 1) : ∃ c : ℂ, f = C c := by
  have h := reciprocalRegularNumerator_natDegree_le b p ω f (by decide : 0 < 1) hω
  exact ⟨f.coeff 0, eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)⟩

/-- Removing the finite-chart branch factor leaves degree at most four
for the opposite primitive character on either normalization. -/
theorem reciprocalRegularOppositeNumerator_degree_le_four
    (ω : Ω[ReciprocalOpenRing b p⁄ℂ]) (f : ℂ[X])
    (hω : kaehlerChartPullback (reciprocalOpenToField b p) ω =
      numeratorDifferential b p (f * oppositeBranchFactor b p) (b.coverDegree - 1)) :
    f.natDegree ≤ 4 := by
  by_cases hf : f = 0
  · simp [hf]
  have hk : 0 < b.coverDegree - 1 := by cases b <;> decide
  have h := reciprocalRegularNumerator_natDegree_le b p ω _ hk hω
  rw [natDegree_mul hf (oppositeBranchFactor_ne_zero b p), oppositeBranchFactor_degree] at h
  cases b <;> norm_num [CoverType.coverDegree, CoverType.firstExponent] at h <;> omega

#print axioms reciprocalRegularNumerator_natDegree_le
#print axioms reciprocalRegularFirstNumerator_constant
#print axioms reciprocalRegularOppositeNumerator_degree_le_four

end

end MumfordUpstream.CyclicPeriodCompactCurve
