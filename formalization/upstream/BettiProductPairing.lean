import MumfordUpstream.BettiProductTrace
import MumfordUpstream.ExternalCupGraded
import OAI.AlgebraicTopology.Cohomology.Singular.RepresentativesNaturality

/-! # The product of the actual rational Betti pairings -/

namespace Mumford.Betti

open CategoryTheory OAI.AlgebraicGeometry OAI.AlgebraicTopology
open Cohomology.Singular
open Products.CupCohomology Products.CupCohomologyAlgebra
open Mumford.ExternalCupKoszul
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Evaluation on the canonical fundamental class in top Betti degree. -/
def integralOnTop (X : Variety) (d : ℕ) (hd : d = 2 * X.complexDimension) :
    X.rationalCohomology d →ₗ[ℚ] ℚ :=
  (LinearMap.applyₗ' ℚ (rationalFundamental X d hd)).comp
    (Evaluation.singularEvaluation (ModuleCat.of ℚ ℚ) (TopCat.of X.analyticSpace) d)

private theorem integralOnTop_eq_pairing (X : Variety) (d : ℕ) (hd : d = 2 * X.complexDimension)
    (a : X.rationalCohomology d) :
    integralOnTop X d hd a = pairing X d 0 hd a
      (singularCohomologyCupUnit (R := ℚ) (TopCat.of X.analyticSpace)) := by
  rw [pairing_eq_evaluate_cup]
  change integralOnTop X d hd a = integralOnTop X d hd
    (cohomologyCup (R := ℚ) (TopCat.toSSet.obj (TopCat.of X.analyticSpace)) d 0 a
      (cohomologyCupUnit (TopCat.toSSet.obj (TopCat.of X.analyticSpace))))
  rw [cohomologyCup_cupUnit]

private theorem integralOnTop_cast (X : Variety) {d e : ℕ} (h : d = e)
    (hd : d = 2 * X.complexDimension) (he : e = 2 * X.complexDimension) (a : X.rationalCohomology d) :
    integralOnTop X e he
      (cohomologyCast (TopCat.toSSet.obj (TopCat.of X.analyticSpace)) (ModuleCat.of ℚ ℚ) h a) =
    integralOnTop X d hd a := by
  cases h
  rfl

/-- Pullback preserves the canonical degree-zero cup unit. -/
theorem pullback_cupUnit {X Y : Variety} (f : X.toOver ⟶ Y.toOver) :
    pullback f 0 (singularCohomologyCupUnit (R := ℚ) (TopCat.of Y.analyticSpace)) =
      singularCohomologyCupUnit (R := ℚ) (TopCat.of X.analyticSpace) := by
  unfold singularCohomologyCupUnit cohomologyCupUnit
  change Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) (pointsMap f) 0 _ = _
  rw [RepresentativesNaturality.singularCohomologyPullback_class]
  congr 1
  apply Subtype.ext
  exact Products.Cup.cupUnit_pullback (TopCat.toSSet.map (pointsMap f))

private theorem integralOnTop_pushforward {P Y : Variety} (f : P.toOver ⟶ Y.toOver)
    (d e : ℕ) (hd : d = 2 * P.complexDimension) (he : e = 2 * Y.complexDimension)
    (a : P.rationalCohomology d) :
    integralOnTop Y e he (pushforward f d e 0 hd he a) = integralOnTop P d hd a := by
  rw [integralOnTop_eq_pairing, Mumford.Betti.pairing_pushforward, pullback_cupUnit, ← integralOnTop_eq_pairing]

private def rationalTopEquiv (X : Variety) [PathConnectedSpace X.analyticSpace] :
    X.rationalCohomology (2 * X.complexDimension) ≃ₗ[ℚ] ℚ :=
  (X.poincareDuality (2 * X.complexDimension) 0 rfl).toLinearEquiv.trans
    (Duality.Poincare.Euclidean.rationalSingularH0Iso (TopCat.of X.analyticSpace)).toLinearEquiv

private theorem integralOnTop_ne_zero (X : Variety) [PathConnectedSpace X.analyticSpace]
    {a : X.rationalCohomology (2 * X.complexDimension)} (ha : a ≠ 0) :
    integralOnTop X (2 * X.complexDimension) rfl a ≠ 0 := by
  intro hzero
  apply ha
  apply eq_of_pairing_eq X (2 * X.complexDimension) 0 rfl
  intro z
  obtain ⟨s, rfl⟩ := degreeZero_eq_smul_unit X _ a ha z
  simp only [← pairingLinear_apply, map_smul, map_zero, LinearMap.zero_apply]
  rw [pairingLinear_apply, ← integralOnTop_eq_pairing, hzero, smul_zero]

/-- For fixed actual product projections, the top-degree exterior cup
integral is the product of the two integrals times a nonzero rational scalar.
The scalar is independent of all classes being integrated. -/
theorem exists_product_integral_factor {X Y P : Variety} [PathConnectedSpace X.analyticSpace]
    [PathConnectedSpace Y.analyticSpace] [PathConnectedSpace P.analyticSpace]
    (first : P.toOver ⟶ X.toOver) (second : P.toOver ⟶ Y.toOver)
    (e : TopCat.of (X.analyticSpace × Y.analyticSpace) ⟶ TopCat.of P.analyticSpace)
    (he₁ : e ≫ pointsMap first = TopCat.prodFst (X := TopCat.of X.analyticSpace) (Y := TopCat.of Y.analyticSpace))
    (he₂ : e ≫ pointsMap second = TopCat.prodSnd (X := TopCat.of X.analyticSpace) (Y := TopCat.of Y.analyticSpace))
    (hP : P.complexDimension = X.complexDimension + Y.complexDimension) :
    ∃ κ : ℚ, κ ≠ 0 ∧ ∀ (a : X.rationalCohomology (2 * X.complexDimension))
      (b : Y.rationalCohomology (2 * Y.complexDimension)),
      integralOnTop P (2 * X.complexDimension + 2 * Y.complexDimension) (by omega)
        (externalCup (pointsMap first) (pointsMap second) (2 * X.complexDimension) (2 * Y.complexDimension)
          (a ⊗ₜ[ℚ] b)) =
      κ * (integralOnTop X (2 * X.complexDimension) rfl a) * (integralOnTop Y (2 * Y.complexDimension) rfl b) := by
  let d := 2 * X.complexDimension
  let q := 2 * Y.complexDimension
  let a := (rationalTopEquiv X).symm 1
  let b := (rationalTopEquiv Y).symm 1
  have ha : a ≠ 0 := by simp [a]
  have hb : b ≠ 0 := by simp [b]
  obtain ⟨c, hc, ht⟩ := exists_product_top_trace first second e he₁ he₂ hP ha hb
  have hi : integralOnTop X d rfl a ≠ 0 := integralOnTop_ne_zero X ha
  refine ⟨c / integralOnTop X d rfl a, div_ne_zero hc hi, ?_⟩
  intro a' b'
  have hdim : Module.finrank ℚ (X.rationalCohomology d) = 1 := by
    simpa only [Module.finrank_self] using (rationalTopEquiv X).finrank_eq
  obtain ⟨s, rfl⟩ := (finrank_eq_one_iff_of_nonzero' a ha).mp hdim a'
  have hb' : integralOnTop P (d + q) (by omega)
      (externalCup (pointsMap first) (pointsMap second) d q (a ⊗ₜ[ℚ] b')) =
      c * integralOnTop Y q rfl b' := by
    have H := congrArg (integralOnTop Y q rfl) (ht q 0 rfl b')
    rw [integralOnTop_cast Y (Nat.zero_add q) (by omega) rfl,
      integralOnTop_pushforward second (d + q) (0 + q) (by omega) (by omega)] at H
    simpa only [map_smul, smul_eq_mul] using H
  simp only [← TensorProduct.smul_tmul', map_smul, smul_eq_mul]
  change s * integralOnTop P (d + q) (by omega)
    (externalCup (pointsMap first) (pointsMap second) d q (a ⊗ₜ[ℚ] b')) =
    c / integralOnTop X d rfl a * (s * integralOnTop X d rfl a) * integralOnTop Y q rfl b'
  rw [hb']
  field_simp

/-- The actual complementary-degree pairings of exterior pure tensors
factor after the product scalar and the standard Koszul sign. -/
theorem exists_product_pairing_factor {X Y P : Variety} [PathConnectedSpace X.analyticSpace]
    [PathConnectedSpace Y.analyticSpace] [PathConnectedSpace P.analyticSpace]
    (first : P.toOver ⟶ X.toOver) (second : P.toOver ⟶ Y.toOver)
    (e : TopCat.of (X.analyticSpace × Y.analyticSpace) ⟶ TopCat.of P.analyticSpace)
    (he₁ : e ≫ pointsMap first = TopCat.prodFst (X := TopCat.of X.analyticSpace) (Y := TopCat.of Y.analyticSpace))
    (he₂ : e ≫ pointsMap second = TopCat.prodSnd (X := TopCat.of X.analyticSpace) (Y := TopCat.of Y.analyticSpace))
    (hP : P.complexDimension = X.complexDimension + Y.complexDimension) :
    ∃ κ : ℚ, κ ≠ 0 ∧ ∀ (p q r s : ℕ) (hX : p + r = 2 * X.complexDimension)
      (hY : q + s = 2 * Y.complexDimension)
      (a : X.rationalCohomology p) (b : Y.rationalCohomology q)
      (c : X.rationalCohomology r) (d : Y.rationalCohomology s),
      pairing P (p + q) (r + s) (by omega)
        (externalCup (pointsMap first) (pointsMap second) p q (a ⊗ₜ[ℚ] b))
        (externalCup (pointsMap first) (pointsMap second) r s (c ⊗ₜ[ℚ] d)) =
      (-1 : ℚ) ^ (q * r) * κ * pairing X p r hX a c * pairing Y q s hY b d := by
  obtain ⟨κ, hκ, hfactor⟩ := exists_product_integral_factor first second e he₁ he₂ hP
  refine ⟨κ, hκ, ?_⟩
  intro p q r s hX hY a b c d
  rw [pairing_eq_evaluate_cup, pairing_eq_evaluate_cup, pairing_eq_evaluate_cup]
  let CP := singularCohomologyCup (TopCat.of P.analyticSpace) (p + q) (r + s)
    (externalCup (pointsMap first) (pointsMap second) p q (a ⊗ₜ[ℚ] b))
    (externalCup (pointsMap first) (pointsMap second) r s (c ⊗ₜ[ℚ] d))
  let CX := singularCohomologyCup (TopCat.of X.analyticSpace) p r a c
  let CY := singularCohomologyCup (TopCat.of Y.analyticSpace) q s b d
  change integralOnTop P ((p + q) + (r + s)) (by omega) CP =
    (-1 : ℚ) ^ (q * r) * κ * integralOnTop X (p + r) hX CX * integralOnTop Y (q + s) hY CY
  rw [← integralOnTop_cast P (add_add_add_comm p q r s) (by omega) (by omega) CP]
  have hCup := cup_external_mul_external (pointsMap first) (pointsMap second) p q r s a b c d
  change cohomologyCast (TopCat.toSSet.obj (TopCat.of P.analyticSpace)) (ModuleCat.of ℚ ℚ)
    (add_add_add_comm p q r s) CP = (-1 : ℚ) ^ (q * r) •
      externalCup (pointsMap first) (pointsMap second) (p + r) (q + s) (CX ⊗ₜ[ℚ] CY) at hCup
  rw [hCup, map_smul, smul_eq_mul]
  have hfactor' (dx dy : ℕ) (hx : dx = 2 * X.complexDimension) (hy : dy = 2 * Y.complexDimension)
      (x : X.rationalCohomology dx) (y : Y.rationalCohomology dy) :
      integralOnTop P (dx + dy) (by omega)
        (externalCup (pointsMap first) (pointsMap second) dx dy (x ⊗ₜ[ℚ] y)) =
        κ * integralOnTop X dx hx x * integralOnTop Y dy hy y := by
    subst dx
    subst dy
    exact hfactor x y
  rw [hfactor' _ _ hX hY]
  ring

#print axioms exists_product_integral_factor
#print axioms exists_product_pairing_factor

end

end Mumford.Betti
