import MumfordUpstream.CurveTransposeComposition

/-! Proper pushforward transports actual curve corrections between
fivefolds without changing their source curves. -/

namespace Mumford.Betti

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry
open OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Cycles.Functoriality
open Mumford.GeometricCorrespondences
open Products.CupCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

/-- A curve correspondence presented by its cycle on the native product. -/
def nativeCurveCycle {C X : Mumford.Betti.Variety} (hC : C.complexDimension = 1)
    (hX : X.complexDimension = 5)
    (z : RationalDimensionCycle (nativeProduct C X) 3) : CurveCorrespondence C X where
  curveDimension := hC
  targetDimension := hX
  product := nativeProduct C X
  first := nativeProductFst C X
  second := nativeProductSnd C X
  isProduct := nativeProductLimit C X
  productDimension := by rw [nativeProduct_dim,hC,hX]
  cycle := z

private theorem curveCup_swap (P : Mumford.Betti.Variety)
    (a : P.rationalCohomology 1) (b : P.rationalCohomology 6) :
    singularCohomologyCup (TopCat.of P.analyticSpace) 1 6 a b =
      singularCohomologyCup (TopCat.of P.analyticSpace) 6 1 b a := by
  have h := Products.CupGradedCommutativity.singularCohomologyCup_graded_comm
    (TopCat.of P.analyticSpace) a b
  norm_num [Products.CupCohomologyAlgebra.cohomologyCast] at h
  exact h

/-- Transfer a curve correspondence by proper pushforward of its actual
cycle along the map of curve products. Its Betti action is the same
proper pushforward after the original action. -/
theorem exists_curveCorrespondence_properPush {C X Y : Mumford.Betti.Variety}
    (Z : CurveCorrespondence C X) (hY : Y.complexDimension = 5)
    (f : X.toOver ⟶ Y.toOver) :
    ∃ z' : RationalDimensionCycle (nativeProduct C Y) 3,
      (nativeCurveCycle Z.curveDimension hY z').forward =
        (pushforward f 5 5 5 (by simp [Z.targetDimension]) (by simp [hY])).comp Z.forward := by
  let P := nativeProduct C Y
  let pr₁ := nativeProductFst C Y
  let pr₂ := nativeProductSnd C Y
  let w : Z.product.toOver ⟶ P.toOver := lift Z.first (Z.second ≫ f)
  have hw₁ : w ≫ pr₁ = Z.first := lift_fst _ _
  have hw₂ : w ≫ pr₂ = Z.second ≫ f := lift_snd _ _
  have hP : P.complexDimension = 6 := by rw [nativeProduct_dim,Z.curveDimension,hY]
  have hZ := Z.productDimension
  let z' := UnitCap.cyclePushforward w (projectiveMap_isProper w) 3 3 (by omega) Z.cycle
  have hClass : P.rationalCycleClass 3 z' =
      pushforward w 6 6 6 (by omega) (by omega) (Z.product.rationalCycleClass 3 Z.cycle) := by
    rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
    rw [DimensionPreserving.Construction.cycleClass_proper_pushforward,
      ← CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
    exact DFunLike.congr_fun (evenPushforward_eq_native w (projectiveMap_isProper w)
      3 3 6 (by omega) (by omega) (by omega)) _
  refine ⟨z',LinearMap.ext fun x => ?_⟩
  let c := Z.product.rationalCycleClass 3 Z.cycle
  let u := singularCohomologyCup (TopCat.of Z.product.analyticSpace) 6 1 c (pullback Z.first 1 x)
  have hP₇ : 7 + 5 = 2 * P.complexDimension := by omega
  have hZ₇ : 7 + 5 = 2 * Z.product.complexDimension := by omega
  have hY₅ : 5 + 5 = 2 * Y.complexDimension := by omega
  change pushforward pr₂ 7 5 5 hP₇ hY₅
      (singularCohomologyCup (TopCat.of P.analyticSpace) 1 6 (pullback pr₁ 1 x)
        (P.rationalCycleClass 3 z')) =
    pushforward f 5 5 5 (by simp [Z.targetDimension]) hY₅
      (pushforward Z.second 7 5 5 hZ₇ (by simp [Z.targetDimension])
        (singularCohomologyCup (TopCat.of Z.product.analyticSpace) 1 6 (pullback Z.first 1 x) c))
  rw [curveCup_swap P,curveCup_swap Z.product,
    hClass,← pushforward_cup_pullback w 6 6 1 5 (by omega) (by omega) hZ₇ hP₇,
    pushforward_comp_eval,hw₂,pullback_comp_eval,hw₁]
  exact (pushforward_comp_eval Z.second f 7 5 5 5
    hZ₇ (by simp [Z.targetDimension]) hY₅ u).symm

/-- Rational linear combinations of proper maps carry the image of an
actual curve correction to the image of another actual curve correction.
In particular the finite group averages used in the quotient are allowed. -/
theorem exists_curveCorrespondence_weightedPushSum {C X Y : Mumford.Betti.Variety}
    {I : Type} [Fintype I] (Z : CurveCorrespondence C X) (hY : Y.complexDimension = 5)
    (f : I → (X.toOver ⟶ Y.toOver)) (r : I → ℚ) :
    ∃ z' : RationalDimensionCycle (nativeProduct C Y) 3,
      (nativeCurveCycle Z.curveDimension hY z').forward =
        (∑ i, r i • pushforward (f i) 5 5 5
          (by simp [Z.targetDimension]) (by simp [hY])).comp Z.forward := by
  classical
  choose z hz using fun i => exists_curveCorrespondence_properPush Z hY (f i)
  let P := nativeProduct C Y
  let pr₁ := nativeProductFst C Y
  let pr₂ := nativeProductSnd C Y
  let z' : RationalDimensionCycle P 3 := ∑ i, r i • z i
  have hP : P.complexDimension = 6 := by rw [nativeProduct_dim,Z.curveDimension,hY]
  have hP₇ : 7 + 5 = 2 * P.complexDimension := by omega
  have hY₅ : 5 + 5 = 2 * Y.complexDimension := by omega
  refine ⟨z',LinearMap.ext fun a => ?_⟩
  change pushforward pr₂ 7 5 5 hP₇ hY₅
      (singularCohomologyCup (TopCat.of P.analyticSpace) 1 6 (pullback pr₁ 1 a)
        (P.rationalCycleClass 3 z')) = _
  simp only [z',map_sum,map_smul,LinearMap.comp_apply,LinearMap.sum_apply,LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg (r i • ·) ?_
  exact DFunLike.congr_fun (hz i) a

#print axioms exists_curveCorrespondence_properPush
#print axioms exists_curveCorrespondence_weightedPushSum

end

end Mumford.Betti
