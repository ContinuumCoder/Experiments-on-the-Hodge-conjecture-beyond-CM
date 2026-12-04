import MumfordUpstream.BettiProductNormalization
import OAI.AlgebraicTopology.Duality.Poincare.Euclidean

/-! # Uniform rational normalization of projective product integration -/

namespace Mumford.Betti

open CategoryTheory OAI.AlgebraicGeometry OAI.AlgebraicTopology
open Cohomology.Singular
open Products.CupCohomology Products.CupCohomologyAlgebra
open Mumford.ExternalCupKoszul
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The canonical cup unit spans degree-zero Betti cohomology on a
path-connected variety with a nonzero Betti class. -/
theorem degreeZero_eq_smul_unit (Y : Variety) [PathConnectedSpace Y.analyticSpace]
    (p : ℕ) (b : Y.rationalCohomology p) (hb : b ≠ 0) (v : Y.rationalCohomology 0) :
    ∃ c : ℚ, v = c • singularCohomologyCupUnit (R := ℚ) (TopCat.of Y.analyticSpace) := by
  let T := TopCat.of Y.analyticSpace
  let u := singularCohomologyCupUnit (R := ℚ) T
  have hu : u ≠ 0 := by
    intro h
    have H := cohomologyCupUnit_cup (R := ℚ) (TopCat.toSSet.obj T) b
    change cohomologyCast (TopCat.toSSet.obj T) (ModuleCat.of ℚ ℚ) (Nat.zero_add p)
      (singularCohomologyCup T 0 p u b) = b at H
    rw [h, map_zero, LinearMap.zero_apply, map_zero] at H
    exact hb H.symm
  let e := (Duality.Poincare.Euclidean.rationalSingularH0Iso T).toLinearEquiv
  let F := UniversalCoefficient.singularUniversalCoefficientEquiv (F := ℚ) T 0
  let t := e.symm 1
  have hxt (x : (Evaluation.singularScalarChains (R := ℚ) T).homology 0) :
      x = e x • t := by
    apply e.injective
    simp [t]
  have hu' : F u t ≠ 0 := by
    intro hh
    apply hu
    apply F.injective
    apply LinearMap.ext
    intro x
    calc
      F u x = F u (e x • t) := congrArg (F u) (hxt x)
      _ = F 0 x := by simp only [map_smul, hh, smul_zero, map_zero, LinearMap.zero_apply]
  refine ⟨F v t / F u t, F.injective ?_⟩
  apply LinearMap.ext
  intro x
  calc
    F v x = F v (e x • t) := congrArg (F v) (hxt x)
    _ = F ((F v t / F u t) • u) (e x • t) := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hu']
    _ = F ((F v t / F u t) • u) x := congrArg _ (hxt x).symm

private theorem pushforward_same_complement {P Y : Variety} (f : P.toOver ⟶ Y.toOver) (r s : ℕ)
    {n n' : ℕ} (hn : n = n') (hP : r + n = 2 * P.complexDimension) (hY : s + n = 2 * Y.complexDimension)
    (hP' : r + n' = 2 * P.complexDimension) (hY' : s + n' = 2 * Y.complexDimension) :
    pushforward f r s n hP hY = pushforward f r s n' hP' hY' := by
  cases hn
  rfl

/-- A single nonzero rational scalar normalizes integration of a fixed nonzero
top class of the first factor in every degree of the second factor. -/
theorem exists_product_top_trace {X Y P : Variety} [PathConnectedSpace P.analyticSpace]
    [PathConnectedSpace Y.analyticSpace] (first : P.toOver ⟶ X.toOver) (second : P.toOver ⟶ Y.toOver)
    (e : TopCat.of (X.analyticSpace × Y.analyticSpace) ⟶ TopCat.of P.analyticSpace)
    (he₁ : e ≫ pointsMap first = TopCat.prodFst (X := TopCat.of X.analyticSpace) (Y := TopCat.of Y.analyticSpace))
    (he₂ : e ≫ pointsMap second = TopCat.prodSnd (X := TopCat.of X.analyticSpace) (Y := TopCat.of Y.analyticSpace))
    (hP : P.complexDimension = X.complexDimension + Y.complexDimension)
    {a : X.rationalCohomology (2 * X.complexDimension)} (ha : a ≠ 0)
    {b : Y.rationalCohomology (2 * Y.complexDimension)} (hb : b ≠ 0) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ (q n : ℕ) (hY : q + n = 2 * Y.complexDimension) (z : Y.rationalCohomology q),
      cohomologyCast (TopCat.toSSet.obj (TopCat.of Y.analyticSpace)) (ModuleCat.of ℚ ℚ) (Nat.zero_add q)
        (pushforward second (2 * X.complexDimension + q) (0 + q) n (by omega) (by omega)
          (externalCup (pointsMap first) (pointsMap second) (2 * X.complexDimension) q (a ⊗ₜ[ℚ] z))) = c • z := by
  let d := 2 * X.complexDimension
  let n₀ := 2 * Y.complexDimension + 0
  let a₀ := pullback first d a
  let v := pushforward second d 0 n₀ (by omega) (by omega) a₀
  have hv : v ≠ 0 := pushforward_top_pullback_ne_zero first second e he₁ he₂ hP ha hb
  obtain ⟨c, hc⟩ := degreeZero_eq_smul_unit Y _ b hb v
  refine ⟨c, ?_, ?_⟩
  · intro hzero
    exact hv (by simpa only [hzero, zero_smul] using hc)
  · intro q n hY z
    have hn : q + n = n₀ := by omega
    rw [pushforward_externalCup_top first second n q hP (by omega),
      pushforward_same_complement second d 0 hn (by omega) (by omega) (by omega) (by omega)]
    change cohomologyCast (TopCat.toSSet.obj (TopCat.of Y.analyticSpace)) (ModuleCat.of ℚ ℚ) (Nat.zero_add q)
      (singularCohomologyCup (TopCat.of Y.analyticSpace) 0 q v z) = _
    rw [hc, map_smul, LinearMap.smul_apply, map_smul]
    exact congrArg (c • ·) (cohomologyCupUnit_cup (R := ℚ) (TopCat.toSSet.obj (TopCat.of Y.analyticSpace)) z)

#print axioms exists_product_top_trace

end

end Mumford.Betti
