import MumfordUpstream.CyclicPeriodCompactBettiDeck
import Mathlib.Data.Finset.Card

/-! Powers of actual geometric deck transformations on their Betti
characters. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem power_coverDegree (b : CoverType) (z : ℂ)
    (hz : z ^ b.coverDegree = 1) (n : ℕ) : (z^n) ^ b.coverDegree = 1 := by
  rw [pow_right_comm,hz,one_pow]

/-- The power of the native map on a Betti character acts by the same
power of its eigenvalue. -/
theorem compactPeriodBettiH1Deck_pow_character (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (z : ℂ) (hz : z ^ b.coverDegree = 1)
    (a : ℂ) (x : compactPeriodBettiH1 b p hp)
    (hx : (compactPeriodBettiH1Deck b p hp z hz).hom x = a • x) (n : ℕ) :
    (compactPeriodBettiH1Deck b p hp (z^n) (power_coverDegree b z hz n)).hom x = a^n • x := by
  induction n with
  | zero =>
    simp only [pow_zero,compactPeriodBettiH1Deck_one,one_smul]
    rfl
  | succ n ih =>
    have h := congrArg (fun e => e.hom x)
      (compactPeriodBettiH1Deck_trans b p hp (z^n) z (power_coverDegree b z hz n) hz)
    change (compactPeriodBettiH1Deck b p hp z hz).hom
      ((compactPeriodBettiH1Deck b p hp (z^n) (power_coverDegree b z hz n)).hom x) =
      (compactPeriodBettiH1Deck b p hp (z^n*z) _).hom x at h
    have hStep : compactPeriodBettiH1Deck b p hp (z^(n+1)) (power_coverDegree b z hz (n+1)) =
        compactPeriodBettiH1Deck b p hp (z^n*z) (by rw [mul_pow,power_coverDegree b z hz n,hz,mul_one]) := by
      congr 1
    rw [hStep,← h,ih,map_smul,hx,smul_smul,pow_succ]

/-- The four root rotations and the inverse ordinary elliptic
character have trivial total character on the matching labels. -/
theorem gaussian_matching_character_product (a : ℂ) (ha : a ≠ 0) (j : Fin 4 → ℕ) :
    (∏ i, a ^ j i) * a⁻¹ ^ (∑ i, j i) = 1 := by
  rw [Finset.prod_pow_eq_pow_sum,← mul_pow,mul_inv_cancel₀ ha,one_pow]

#print axioms compactPeriodBettiH1Deck_pow_character
#print axioms gaussian_matching_character_product

end
end MumfordUpstream.CyclicPeriodCompactCurve
