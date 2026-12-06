import MumfordUpstream.BoundaryLocalizationFromNeighborhood
import MumfordUpstream.CurveLefschetzInvariantCorrection
import MumfordUpstream.BettiProjectionFormula

/-! The image of middle-degree restriction to a fourfold fibre can be
tested against the primitive part of the complementary Gysin image. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory
open Mumford.Coniveau (exists_pairing_separator geometricConiveau)
open OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicTopology.Products.CupCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev cup (X : Variety) (p q : ℕ) :=
  singularCohomologyCup (R := ℚ) (TopCat.of X.analyticSpace) p q

private theorem cup_two_three (X : Variety) (c : X.rationalCohomology 2)
    (a : X.rationalCohomology 3) : cup X 2 3 c a = cupAmple X c a := by
  have h := Products.CupGradedCommutativity.singularCohomologyCup_graded_comm
    (TopCat.of X.analyticSpace) c a
  norm_num [Products.CupCohomologyAlgebra.cohomologyCast] at h
  exact h

/-- If the degree-three Gysin image has zero intersection with the
primitive middle cohomology, then every restriction of a degree-five
class is attained by cupping a global degree-three class with the
polarization. -/
theorem exists_lefschetzLift_of_noPrimitiveGysinImage {X F : Variety}
    (hX : X.complexDimension = 5) (hF : F.complexDimension = 4)
    (j : F.toOver ⟶ X.toOver) (c : X.rationalCohomology 2)
    (hPrimitive : ∀ b : F.rationalCohomology 3,
      cup X 5 2 (pushforward j 3 5 5 (by omega) (by omega) b) c = 0 →
        pushforward j 3 5 5 (by omega) (by omega) b = 0)
    (x : X.rationalCohomology 5) :
    ∃ a : X.rationalCohomology 3, pullback j 5 (cupAmple X c a) = pullback j 5 x := by
  let G := (pullback j 5).comp (cupAmple X c)
  by_contra h
  have hm : pullback j 5 x ∉ G.range := h
  obtain ⟨b, hb, hAnn⟩ :=
    exists_pairing_separator F 5 3 (by omega) G.range hm
  let z := pushforward j 3 5 5 (by omega) (by omega) b
  have hz : cup X 5 2 z c = 0 := by
    apply eq_of_pairing_eq X 7 3 (by omega)
    intro a
    rw [← pairingLinear_apply X 7 3 (by omega) 0 a, map_zero, LinearMap.zero_apply]
    have hzero := hAnn (pullback j 5 (cupAmple X c a)) ⟨a, rfl⟩
    calc
      pairing X 7 3 (by omega) (cup X 5 2 z c) a =
          pairing X 5 5 (by omega) z (cup X 2 3 c a) :=
        pairing_cup_assoc X 5 2 3 (by omega) (by omega) z c a
      _ = pairing F 3 5 (by omega) b (pullback j 5 (cupAmple X c a)) := by
        rw [cup_two_three]
        exact pairing_pushforward j 3 5 5 (by omega) (by omega) b (cupAmple X c a)
      _ = 0 := by
        rw [pairing_graded_comm F 3 5 (by omega) (by omega), hzero, smul_zero]
  have hz₀ : z = 0 := hPrimitive b hz
  have hPair : pairing F 3 5 (by omega) b (pullback j 5 x) = 0 := by
    rw [← pairing_pushforward j 3 5 5 (by omega) (by omega), show
      pushforward j 3 5 5 (by omega) (by omega) b = z from rfl, hz₀,
      ← pairingLinear_apply X 5 5 (by omega) 0 x, map_zero, LinearMap.zero_apply]
  exact hb (by rw [pairing_graded_comm F 5 3 (by omega) (by omega), hPair, smul_zero])

/-- An invariant divisor class shifts global degree-three classes to
coniveau two. An odd degree-five restriction lifted in this way can
be attained by an odd class in that coniveau. -/
theorem exists_oddConiveauTwo_lift_of_lefschetzRestriction {X F : Variety}
    (j : F.toOver ⟶ X.toOver) (r : X.toOver ⟶ X.toOver) (rF : F.toOver ⟶ F.toOver)
    (hInv : r ≫ r = 𝟙 _) (hj : j ≫ r = rF ≫ j)
    (c : X.rationalCohomology 2) (hc : pullback r 2 c = c)
    (hCup : ∀ a, cupAmple X c a ∈ geometricConiveau X 2 5)
    (x : X.rationalCohomology 5) (hOdd : pullback r 5 x = -x)
    (a : X.rationalCohomology 3)
    (ha : pullback j 5 (cupAmple X c a) = pullback j 5 x) :
    ∃ y ∈ geometricConiveau X 2 5, pullback r 5 y = -y ∧ pullback j 5 y = pullback j 5 x := by
  have hCom (u : X.rationalCohomology 3) :
      pullback r 5 (cupAmple X c u) = cupAmple X c (pullback r 3 u) := by
    rw [pullback_cupAmple, hc]
  have hSq : pullback r 3 (pullback r 3 a) = a := by
    rw [pullback_comp_eval, hInv]
    let B := Betti.Scheme.schemeBettiFunctor (ModuleCat.of ℚ ℚ) 3
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (B.map_id (Opposite.op X.toOver))) a
  have hSign (v : X.rationalCohomology 5) :
      pullback j 5 (pullback r 5 v) = pullback rF 5 (pullback j 5 v) := by
    rw [pullback_comp_eval, hj, ← pullback_comp_eval]
  have hsa : pullback j 5 (cupAmple X c (pullback r 3 a)) = -pullback j 5 x := by
    rw [← hCom, hSign, ha, ← hSign, hOdd, map_neg]
  let b := (1 / 2 : ℚ) • (a - pullback r 3 a)
  have hb : pullback r 3 b = -b := by
    simp only [b, map_smul, map_sub, hSq]
    rw [← smul_neg, neg_sub]
  refine ⟨cupAmple X c b, hCup b, ?_, ?_⟩
  · rw [hCom, hb, map_neg]
  · change pullback j 5 (cupAmple X c ((1 / 2 : ℚ) • (a - pullback r 3 a))) = pullback j 5 x
    rw [map_smul, map_sub, map_smul, map_sub, ha, hsa, sub_neg_eq_add, ← two_smul ℚ, smul_smul]
    norm_num

#print axioms exists_lefschetzLift_of_noPrimitiveGysinImage
#print axioms exists_oddConiveauTwo_lift_of_lefschetzRestriction

end
end Mumford.Betti
