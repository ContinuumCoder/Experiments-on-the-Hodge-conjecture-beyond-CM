import MumfordUpstream.BettiProjectionFormula
import MumfordUpstream.ExternalCupKoszul

/-! # Integration of exterior cup terms along a projective product projection -/

namespace Mumford.Betti

open CategoryTheory OAI.AlgebraicGeometry OAI.AlgebraicTopology
open Products.CupCohomology
open Mumford.ExternalCupKoszul
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {X Y P : Variety} (first : P.toOver ⟶ X.toOver) (second : P.toOver ⟶ Y.toOver)

/-- An exterior term in which the first class is in top degree is integrated
by cupping the second class with a single degree-zero pushforward. -/
theorem pushforward_externalCup_top (n q : ℕ)
    (hP : P.complexDimension = X.complexDimension + Y.complexDimension)
    (hY : (0 + q) + n = 2 * Y.complexDimension) (a : X.rationalCohomology (2 * X.complexDimension))
    (b : Y.rationalCohomology q) :
    pushforward second (2 * X.complexDimension + q) (0 + q) n (by omega) hY
      (externalCup (pointsMap first) (pointsMap second) (2 * X.complexDimension) q (a ⊗ₜ[ℚ] b)) =
    singularCohomologyCup (TopCat.of Y.analyticSpace) 0 q
      (pushforward second (2 * X.complexDimension) 0 (q + n) (by omega) (by omega)
        (pullback first (2 * X.complexDimension) a)) b := by
  rw [externalCup_tmul]
  exact pushforward_cup_pullback second (2 * X.complexDimension) 0 q n
    (by omega) hY (by omega) (by omega) (pullback first (2 * X.complexDimension) a) b

/-- Integration kills exterior terms with the wrong first bidegree. This
uses above-dimension vanishing on the first factor, or, dually, on the
complementary test cup on the second factor. -/
theorem pushforward_externalCup_eq_zero (p q r n : ℕ)
    (hP : P.complexDimension = X.complexDimension + Y.complexDimension)
    (hcompl : (p + q) + n = 2 * P.complexDimension) (hY : r + n = 2 * Y.complexDimension)
    (hp : p ≠ 2 * X.complexDimension) (z : X.rationalCohomology p ⊗[ℚ] Y.rationalCohomology q) :
    pushforward second (p + q) r n hcompl hY
      (externalCup (pointsMap first) (pointsMap second) p q z) = 0 := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  | tmul a b =>
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · apply eq_of_pairing_eq Y r n hY
      intro c
      have hc : singularCohomologyCup (TopCat.of Y.analyticSpace) q n b c = 0 := by
        let : Subsingleton (Y.rationalCohomology (q + n)) := ModuleCat.subsingleton_of_isZero
          (Y.singularCohomology_isZero_above_dimension (q + n) (by omega))
        exact Subsingleton.elim (α := Y.rationalCohomology (q + n)) _ _
      have hcompl' : p + (q + n) = 2 * P.complexDimension := by omega
      have hn : pullback second (q + n) (singularCohomologyCup (TopCat.of Y.analyticSpace) q n b c) =
          singularCohomologyCup (TopCat.of P.analyticSpace) q n (pullback second q b) (pullback second n c) :=
        Kunneth.CupPullbackSingular.Construction.CupPullback.singularCohomologyCup_pullback (pointsMap second) q n b c
      change pairing Y r n hY (pushforward second (p + q) r n hcompl hY
        (singularCohomologyCup (TopCat.of P.analyticSpace) p q (pullback first p a) (pullback second q b))) c = _
      rw [pairing_pushforward, pairing_cup_assoc P p q n hcompl hcompl', ← hn, hc, map_zero]
      simp only [← pairingLinear_apply, map_zero, LinearMap.zero_apply]
    · have ha : a = 0 := by
        let : Subsingleton (X.rationalCohomology p) := ModuleCat.subsingleton_of_isZero
          (X.singularCohomology_isZero_above_dimension p hgt)
        exact Subsingleton.elim _ _
      simp only [ha, TensorProduct.zero_tmul, map_zero]

#print axioms pushforward_externalCup_top
#print axioms pushforward_externalCup_eq_zero

end

end Mumford.Betti
