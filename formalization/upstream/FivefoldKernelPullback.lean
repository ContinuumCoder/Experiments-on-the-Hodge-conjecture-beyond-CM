import MumfordUpstream.CurveTransposeComposition

/-! # A degree-five kernel precomposed with actual projective pullback -/

namespace Mumford.Betti

open CategoryTheory CartesianMonoidalCategory OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction
open OAI.AlgebraicTopology.Products.CupCohomology
open Mumford.GeometricCorrespondences

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

/-- If `f` is the actual comparison from the fivefold to the higher
dimensional source, precomposition by its Betti pullback is realized by
proper pushforward of the cycle along `f × id`. This gives codimension
eighteen when the new source has dimension twenty. -/
theorem exists_fivefold_kernel_precompose_pullback {X Y A : Variety} (f : X.toOver ⟶ Y.toOver)
    (hX : X.complexDimension = 5) (c : ℕ) (hY : Y.complexDimension = c + 2)
    (n : ℕ) (hA : 1 + n = 2 * A.complexDimension) (z : RationalDimensionCycle (nativeProduct X A) 3) :
    ∃ w : RationalDimensionCycle (nativeProduct Y A) c,
      rationalGradedCycleAction (nativeProductFst Y A) (nativeProductSnd Y A) c 5 1 n
        (by rw [nativeProduct_dim, hY]; omega) hA w =
      (rationalGradedCycleAction (nativeProductFst X A) (nativeProductSnd X A) 3 5 1 n
        (by rw [nativeProduct_dim, hX]; omega) hA z).comp (pullback f 5) := by
  let S := nativeProduct X A
  let T := nativeProduct Y A
  let p₁ := nativeProductFst X A
  let p₂ := nativeProductSnd X A
  let q₁ := nativeProductFst Y A
  let q₂ := nativeProductSnd Y A
  let F : S.toOver ⟶ T.toOver := lift (p₁ ≫ f) p₂
  have hF₁ : F ≫ q₁ = p₁ ≫ f := lift_fst _ _
  have hF₂ : F ≫ q₂ = p₂ := lift_snd _ _
  have hS : S.complexDimension = 5 + A.complexDimension := (nativeProduct_dim X A).trans (by rw [hX])
  have hT : T.complexDimension = c + 2 + A.complexDimension := (nativeProduct_dim Y A).trans (by rw [hY])
  have hS' : (nativeProduct X A).complexDimension = 5 + A.complexDimension := hS
  have hT' : (nativeProduct Y A).complexDimension = c + 2 + A.complexDimension := hT
  let a := S.rationalCycleClass 3 z
  have ha : a ∈ S.geometricAlgebraicClasses 3 := by
    change S.rationalCycleClass 3 z ∈ _
    rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
    exact ⟨z, rfl⟩
  let Φ := Cycles.Functoriality.UnitCap.cohomologyPushforward F (projectiveMap_isProper F) 3 c (by omega)
  have hΦ : Φ a ∈ T.geometricAlgebraicClasses c := by
    apply CycleOperations.CM.Construction.rational_pushforward_algebraic
      Cycles.Functoriality.DimensionPreserving.Construction.cycleClass_proper_pushforward
    exact ha
  obtain ⟨w, hw⟩ := hΦ
  have hClass : T.rationalCycleClass c w = pushforward F 6 (c + c) (5 + n) (by omega) (by omega) a := by
    rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
    exact hw.trans (DFunLike.congr_fun
      (evenPushforward_eq_native F (projectiveMap_isProper F) 3 c (5 + n) (by omega) (by omega) (by omega)) a)
  refine ⟨w, ?_⟩
  apply LinearMap.ext
  intro b
  change pushforward q₂ ((c + c) + 5) 1 n (by omega) hA
      (singularCohomologyCup (TopCat.of T.analyticSpace) (c + c) 5 (T.rationalCycleClass c w) (pullback q₁ 5 b)) =
    pushforward p₂ 11 1 n (by omega) hA
      (singularCohomologyCup (TopCat.of S.analyticSpace) 6 5 a (pullback p₁ 5 (pullback f 5 b)))
  rw [hClass, ← pushforward_cup_pullback F 6 (c + c) 5 n (by omega) (by omega) (by omega) (by omega),
    pushforward_comp_eval, hF₂, pullback_comp_eval, hF₁, ← pullback_comp_eval]

#print axioms exists_fivefold_kernel_precompose_pullback

end

end Mumford.Betti
