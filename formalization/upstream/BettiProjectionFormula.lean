import MumfordUpstream.BettiPushforward
import OAI.AlgebraicTopology.Cohomology.Singular.UniversalCoefficient
import OAI.AlgebraicTopology.Kunneth.CupPullbackSingular
import Mathlib.LinearAlgebra.Dual.Basis

/-! # The projection formula for projective Betti cohomology -/

namespace Mumford.Betti

open CategoryTheory OAI.AlgebraicGeometry OAI.AlgebraicTopology
open Cohomology.Singular
open Products.CupCohomology Products.CupCohomologyAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Complementary-degree tests determine an actual rational Betti class. -/
theorem eq_of_pairing_eq (X : Variety) (r n : ℕ) (h : r + n = 2 * X.complexDimension)
    {a b : X.rationalCohomology r}
    (hab : ∀ c, pairing X r n h a c = pairing X r n h b c) : a = b := by
  let Y := TopCat.of X.analyticSpace
  let H := (Evaluation.singularScalarChains (R := ℚ) Y).homology n
  apply (ConcreteCategory.bijective_of_isIso (X.poincareDuality r n h).hom).injective
  apply (Module.Free.chooseBasis ℚ H).eval_injective
  apply LinearMap.ext
  intro l
  obtain ⟨c, rfl⟩ := (UniversalCoefficient.singularUniversalCoefficientEquiv (F := ℚ) Y n).surjective l
  change UniversalCoefficient.singularUniversalCoefficientEquiv (F := ℚ) Y n c
    ((X.poincareDuality r n h).hom a) =
    UniversalCoefficient.singularUniversalCoefficientEquiv (F := ℚ) Y n c
      ((X.poincareDuality r n h).hom b)
  rw [UniversalCoefficient.singularUniversalCoefficientEquiv_apply]
  exact hab c

private theorem rationalFundamental_cast (X : Variety) {m n : ℕ}
    (hm : m = 2 * X.complexDimension) (hn : n = 2 * X.complexDimension) (h : m = n) :
    (eqToHom (congrArg (fun i =>
      (Evaluation.singularScalarChains (R := ℚ) (TopCat.of X.analyticSpace)).homology i) h))
      (rationalFundamental X m hm) = rationalFundamental X n hn := by
  cases h
  rfl

/-- Pairing a cup product against a complementary class is the same as
pairing the first factor against the cup of the other two. -/
theorem pairing_cup_assoc (X : Variety) (r k n : ℕ)
    (h₁ : (r + k) + n = 2 * X.complexDimension)
    (h₂ : r + (k + n) = 2 * X.complexDimension)
    (a : X.rationalCohomology r) (b : X.rationalCohomology k) (c : X.rationalCohomology n) :
    pairing X (r + k) n h₁ (singularCohomologyCup (TopCat.of X.analyticSpace) r k a b) c =
      pairing X r (k + n) h₂ a (singularCohomologyCup (TopCat.of X.analyticSpace) k n b c) := by
  let Y := TopCat.of X.analyticSpace
  have h := cohomologyCup_assoc (R := ℚ) (TopCat.toSSet.obj Y) (p := r) (q := k) (r := n) a b c
  change cohomologyCast (TopCat.toSSet.obj Y) (ModuleCat.of ℚ ℚ) (Nat.add_assoc r k n)
    (singularCohomologyCup Y (r + k) n (singularCohomologyCup Y r k a b) c) =
    singularCohomologyCup Y r (k + n) a (singularCohomologyCup Y k n b c) at h
  rw [pairing_eq_evaluate_cup, pairing_eq_evaluate_cup, ← h,
    Products.CapTranspose.singularEvaluation_cohomologyCast,
    rationalFundamental_cast X h₂ h₁ (Nat.add_assoc r k n).symm]

/-- Projection formula for an actual projective morphism in arbitrary
cohomological degrees, with the indicated Poincaré complements. -/
theorem pushforward_cup_pullback {X Y : Variety} (f : X.toOver ⟶ Y.toOver) (r s k n : ℕ)
    (hX : (r + k) + n = 2 * X.complexDimension)
    (hY : (s + k) + n = 2 * Y.complexDimension)
    (hX' : r + (k + n) = 2 * X.complexDimension)
    (hY' : s + (k + n) = 2 * Y.complexDimension)
    (a : X.rationalCohomology r) (b : Y.rationalCohomology k) :
    pushforward f (r + k) (s + k) n hX hY
      (singularCohomologyCup (TopCat.of X.analyticSpace) r k a (pullback f k b)) =
    singularCohomologyCup (TopCat.of Y.analyticSpace) s k (pushforward f r s (k + n) hX' hY' a) b := by
  apply eq_of_pairing_eq Y (s + k) n hY
  intro c
  have hn : pullback f (k + n) (singularCohomologyCup (TopCat.of Y.analyticSpace) k n b c) =
      singularCohomologyCup (TopCat.of X.analyticSpace) k n (pullback f k b) (pullback f n c) :=
    Kunneth.CupPullbackSingular.Construction.CupPullback.singularCohomologyCup_pullback (pointsMap f) k n b c
  rw [pairing_pushforward, pairing_cup_assoc X r k n hX hX', ← hn,
    ← pairing_pushforward f r s (k + n) hX' hY', ← pairing_cup_assoc Y s k n hY hY']

#print axioms eq_of_pairing_eq
#print axioms pairing_cup_assoc
#print axioms pushforward_cup_pullback

end

end Mumford.Betti
