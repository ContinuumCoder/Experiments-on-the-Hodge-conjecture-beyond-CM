import MumfordUpstream.FivefoldKernelPullback
import MumfordUpstream.NativeDegreeFiveProduct

/-! # Precomposition of a degree-five correspondence with factor projectors -/

namespace Mumford.Betti

open CategoryTheory CategoryTheory.Limits OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction
open OAI.AlgebraicTopology.Products.CupCohomology
open Mumford.GeometricCorrespondences
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {X A : Variety}

private theorem degreeFiveKernel_precompose_cycle (F : Correspondence X A 3 1)
    (hA : A.complexDimension = 4) (f : X.toOver ⟶ X.toOver) :
    ∃ w : RationalDimensionCycle F.product F.codimension,
      ({F with cycle := w} : Correspondence X A 3 1).realizedDegreeFive hA =
        (F.realizedDegreeFive hA).comp (pullback f 5) := by
  let P := F.product
  let c := F.codimension
  let hfan := BinaryFan.mk (F.first ≫ f) F.second
  let G : P.toOver ⟶ P.toOver := F.isProduct.lift hfan
  have hG₁ : G ≫ F.first = F.first ≫ f := F.isProduct.fac hfan ⟨WalkingPair.left⟩
  have hG₂ : G ≫ F.second = F.second := F.isProduct.fac hfan ⟨WalkingPair.right⟩
  have hPd : (c + c + 5) + 7 = 2 * P.complexDimension := by
    change (F.codimension + F.codimension + 5) + 7 = 2 * F.product.complexDimension
    have h := F.degreeEquation
    omega
  have hAd : 1 + 7 = 2 * A.complexDimension := by omega
  let a := P.rationalCycleClass c F.cycle
  have ha : a ∈ P.geometricAlgebraicClasses c := by
    change P.rationalCycleClass c F.cycle ∈ _
    rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
    exact ⟨F.cycle, rfl⟩
  let Φ := Cycles.Functoriality.UnitCap.cohomologyPushforward G (projectiveMap_isProper G) c c rfl
  have hΦ : Φ a ∈ P.geometricAlgebraicClasses c := by
    apply CycleOperations.CM.Construction.rational_pushforward_algebraic
      Cycles.Functoriality.DimensionPreserving.Construction.cycleClass_proper_pushforward
    exact ha
  obtain ⟨w, hw⟩ := hΦ
  have hClass : P.rationalCycleClass c w = pushforward G (c+c) (c+c) (5+7) (by omega) (by omega) a := by
    rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
    exact hw.trans (DFunLike.congr_fun
      (evenPushforward_eq_native G (projectiveMap_isProper G) c c (5+7) (by omega) (by omega) (by omega)) a)
  refine ⟨w, ?_⟩
  apply LinearMap.ext
  intro u
  change pushforward F.second ((c+c)+5) 1 7 hPd hAd
      (singularCohomologyCup (TopCat.of P.analyticSpace) (c+c) 5 (P.rationalCycleClass c w) (pullback F.first 5 u)) =
    pushforward F.second ((c+c)+5) 1 7 hPd hAd
      (singularCohomologyCup (TopCat.of P.analyticSpace) (c+c) 5 a (pullback F.first 5 (pullback f 5 u)))
  rw [hClass, ← pushforward_cup_pullback G (c+c) (c+c) 5 7 (by omega) (by omega) (by omega) (by omega),
    pushforward_comp_eval, hG₂, pullback_comp_eval, hG₁, ← pullback_comp_eval]

/-- The alternating and label projectors are finite rational linear
combinations of actual pullbacks. Their precomposition with a geometric
kernel has a rational cycle on the same product. -/
theorem exists_degreeFiveKernel_precompose_finset (F : Correspondence X A 3 1)
    (hA : A.complexDimension = 4) {ι : Type*} [Fintype ι]
    (f : ι → (X.toOver ⟶ X.toOver)) (a : ι → ℚ) :
    ∃ T : Correspondence X A 3 1, T.realizedDegreeFive hA =
      (F.realizedDegreeFive hA).comp (∑ i, a i • pullback (f i) 5) := by
  classical
  choose w hw using fun i => degreeFiveKernel_precompose_cycle F hA (f i)
  let action (z : RationalDimensionCycle F.product F.codimension) :=
    ({F with cycle := z} : Correspondence X A 3 1).realizedDegreeFive hA
  let L : RationalDimensionCycle F.product F.codimension →ₗ[ℚ]
      (X.rationalCohomology 5 →ₗ[ℚ] A.rationalCohomology 1) := {
    toFun := action
    map_add' := by
      intro z z'
      apply LinearMap.ext
      intro x
      let P := F.product
      let c := F.codimension
      have hP : ((c+c)+5)+7 = 2 * P.complexDimension := by
        change ((F.codimension + F.codimension) + 5) + 7 = 2 * F.product.complexDimension
        have h := F.degreeEquation
        omega
      let push := pushforward F.second ((c+c)+5) 1 7 hP (by omega)
      let cup := singularCohomologyCup (R := ℚ) (TopCat.of P.analyticSpace) (c+c) 5
      let cl := P.rationalCycleClass c
      let y := pullback F.first 5 x
      change push (cup (cl (z + z')) y) = push (cup (cl z) y) + push (cup (cl z') y)
      rw [map_add, map_add, LinearMap.add_apply, map_add]
    map_smul' := by
      intro s z
      apply LinearMap.ext
      intro x
      exact rationalGradedCycleAction_smul _ _ _ _ _ _ _ _ z s x }
  refine ⟨{F with cycle := (∑ i, a i • w i)}, ?_⟩
  change L (∑ i, a i • w i) = _
  apply LinearMap.ext
  intro u
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  change a i • action (w i) u = _
  exact congrArg (a i • ·) (LinearMap.congr_fun (hw i) u)

#print axioms exists_degreeFiveKernel_precompose_finset

/-- Replace a correspondence that acts on projected classes by a correspondence
on the original classes. The projector is supplied by a finite sum of
pullbacks of actual maps on the source. -/
theorem exists_degreeFiveKernel_realizing_projected_words (F : Correspondence X A 3 1)
    (hA : A.complexDimension = 4) {ι κ : Type*} [Fintype ι]
    (f : ι → (X.toOver ⟶ X.toOver)) (a : ι → ℚ)
    (w : κ → ℂ ⊗[ℚ] X.rationalCohomology 5)
    (y : κ → ℂ ⊗[ℚ] A.rationalCohomology 1)
    (hF : ∀ k, (F.realizedDegreeFive hA).baseChange ℂ
      ((∑ i, a i • pullback (f i) 5 : X.rationalCohomology 5 →ₗ[ℚ]
        X.rationalCohomology 5).baseChange ℂ (w k)) = y k) :
    ∃ T : Correspondence X A 3 1,
      ∀ k, (T.realizedDegreeFive hA).baseChange ℂ (w k) = y k := by
  obtain ⟨T, hT⟩ := exists_degreeFiveKernel_precompose_finset F hA f a
  refine ⟨T, fun k => ?_⟩
  rw [hT, LinearMap.baseChange_comp, LinearMap.comp_apply]
  exact hF k

#print axioms exists_degreeFiveKernel_realizing_projected_words

end

end Mumford.Betti
