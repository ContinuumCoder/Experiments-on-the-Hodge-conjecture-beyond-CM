import MumfordUpstream.BettiPushforward
import MumfordUpstream.CorrespondenceCombinations
import MumfordUpstream.MixedKunnethCoefficientCup

/-! # The action of cycle kernels in all Betti degrees -/

namespace Mumford.GeometricCorrespondences

open CategoryTheory OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open Mumford.MixedKunnethCoefficientCup
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (K : Type*) [Field K] [Algebra ℚ K]

private abbrev cohomology (X : Variety) (p : ℕ) := K ⊗[ℚ] X.rationalCohomology p

/-- The even cycle-class pushforward agrees with the native Poincaré
pushforward whenever the indicated complementary degree exists. -/
theorem evenPushforward_eq_native {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (hf : AlgebraicGeometry.IsProper f.left) (p q n : ℕ)
    (hdeg : p + Y.complexDimension = q + X.complexDimension)
    (hX : (p + p) + n = 2 * X.complexDimension) (hY : (q + q) + n = 2 * Y.complexDimension) :
    Cycles.Functoriality.UnitCap.cohomologyPushforward f hf p q hdeg =
      Mumford.Betti.pushforward f (p + p) (q + q) n hX hY := by
  have hbound : p ≤ X.complexDimension := by omega
  have hn : n = 2 * (X.complexDimension - p) := by omega
  subst n
  rw [Cycles.Functoriality.UnitCap.cohomologyPushforward_eq_poincare _ _ _ _ _ hbound]
  simp only [Mumford.Betti.pushforward, Mumford.Betti.pointsMap, Category.assoc]

/-- Pull back an arbitrary-degree Betti class, cup with an algebraic kernel on
the product, and push forward using Poincaré duality. -/
def gradedCycleAction {X Y P : Variety} (first : P.toOver ⟶ X.toOver)
    (second : P.toOver ⟶ Y.toOver) (c r s n : ℕ)
    (hP : ((c + c) + r) + n = 2 * P.complexDimension)
    (hY : s + n = 2 * Y.complexDimension)
    (z : K ⊗[ℚ] RationalDimensionCycle P c) : cohomology K X r →ₗ[K] cohomology K Y s :=
  ((Mumford.Betti.pushforward second ((c + c) + r) s n hP hY).baseChange K).comp
    ((coefficientBettiCup K (Betti.Scheme.schemePointSpace P.toOver) (c + c) r
      ((P.rationalCycleClass c).baseChange K z)).comp
      ((Mumford.Betti.pullback first r).baseChange K))

namespace Correspondence

variable {X Y : Variety} {p q : ℕ}

/-- The action in degrees `r` and `s` of the same product and cycle used in an
even-degree correspondence. -/
def gradedAction (Γ : Correspondence X Y p q) (r s n : ℕ)
    (hP : ((Γ.codimension + Γ.codimension) + r) + n = 2 * Γ.product.complexDimension)
    (hY : s + n = 2 * Y.complexDimension)
    (z : K ⊗[ℚ] RationalDimensionCycle Γ.product Γ.codimension) :
    cohomology K X r →ₗ[K] cohomology K Y s :=
  gradedCycleAction K Γ.first Γ.second Γ.codimension r s n hP hY z

end Correspondence

private theorem evenCup_eq_gradedCup_cast (P : Variety) (c r : ℕ)
    (a : cohomology K P (c + c)) (b : cohomology K P (r + r)) :
    (degreeCast P (add_add_add_comm c c r r)).baseChange K
      (coefficientBettiCup K (Betti.Scheme.schemePointSpace P.toOver) (c + c) (r + r) a b) =
    coefficientCup K P c r a b := by
  induction a using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul k x =>
    induction b using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul l y =>
      simp only [coefficientBettiCup_tmul, LinearMap.baseChange_tmul, coefficientCup_tmul,
        evenCup, LinearMap.compr₂_apply]

private theorem pushforward_degreeCast {P Y : Variety} (second : P.toOver ⟶ Y.toOver)
    {d e s n : ℕ} (h : d = e) (hd : d + n = 2 * P.complexDimension)
    (he : e + n = 2 * P.complexDimension) (hY : s + n = 2 * Y.complexDimension)
    (a : cohomology K P d) :
    (Mumford.Betti.pushforward second e s n he hY).baseChange K
      ((degreeCast P h).baseChange K a) =
    (Mumford.Betti.pushforward second d s n hd hY).baseChange K a := by
  subst e
  simp [degreeCast]

namespace Correspondence

variable {X Y : Variety} {p q : ℕ}

/-- The old even-degree action is exactly the restriction of the graded
action on the range where the source Poincaré complement has degree `n`. -/
theorem gradedAction_eq_actionWithCoefficients (Γ : Correspondence X Y p q)
    (n : ℕ) (hP : ((Γ.codimension + Γ.codimension) + (p + p)) + n =
      2 * Γ.product.complexDimension) (hY : (q + q) + n = 2 * Y.complexDimension)
    (z : K ⊗[ℚ] RationalDimensionCycle Γ.product Γ.codimension) :
    Γ.gradedAction K (p + p) (q + q) n hP hY z = Γ.actionWithCoefficients K z := by
  let c := Γ.codimension
  have hbound : c + p ≤ Γ.product.complexDimension := by omega
  have hn : n = 2 * (Γ.product.complexDimension - (c + p)) := by omega
  have hP' : ((c + p) + (c + p)) + n = 2 * Γ.product.complexDimension := by omega
  have hpush : Cycles.Functoriality.UnitCap.cohomologyPushforward Γ.second Γ.proper
      (Γ.codimension + p) q Γ.degreeEquation =
      Mumford.Betti.pushforward Γ.second ((c + p) + (c + p)) (q + q) n hP' hY := by
    subst n
    rw [Cycles.Functoriality.UnitCap.cohomologyPushforward_eq_poincare _ _ _ _ _ hbound]
    simp only [Mumford.Betti.pushforward, Mumford.Betti.pointsMap, Category.assoc]
  apply LinearMap.ext
  intro a
  simp only [gradedAction, gradedCycleAction, actionWithCoefficients, hpush, LinearMap.comp_apply]
  change _ = (Mumford.Betti.pushforward Γ.second ((c + p) + (c + p)) (q + q) n hP' hY).baseChange K
    (coefficientCup K Γ.product c p ((Γ.product.rationalCycleClass c).baseChange K z)
      ((Mumford.Betti.pullback Γ.first (p + p)).baseChange K a))
  rw [← evenCup_eq_gradedCup_cast]
  exact (pushforward_degreeCast K Γ.second (add_add_add_comm c c p p) hP hP' hY _).symm

end Correspondence

#print axioms gradedCycleAction
#print axioms Correspondence.gradedAction_eq_actionWithCoefficients

end

end Mumford.GeometricCorrespondences
