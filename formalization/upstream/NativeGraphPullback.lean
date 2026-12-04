import MumfordUpstream.CurveTransposeComposition
import OAI.AlgebraicGeometry.Cycles.Functoriality.SupportClass

/-! # A genuine algebraic graph acts by Betti pullback in arbitrary degree -/

namespace Mumford.Betti

open CategoryTheory CartesianMonoidalCategory OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction
open Products.CupCohomology Products.CupCohomologyAlgebra
open Mumford.GeometricCorrespondences

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

private theorem pushforward_id_cast (X : Variety) (p q n : ℕ) (e : p = q)
    (hp : p + n = 2 * X.complexDimension) (hq : q + n = 2 * X.complexDimension)
    (a : X.rationalCohomology p) :
    pushforward (𝟙 X.toOver) p q n hp hq a =
      cohomologyCast (TopCat.toSSet.obj (TopCat.of X.analyticSpace)) (ModuleCat.of ℚ ℚ) e a := by
  subst q
  exact pushforward_id X p n hp a

/-- Pushing the entire source along the closed graph yields a rational
cycle whose action on actual Betti cohomology is contravariant pullback.
The same construction applies to degree five on the auxiliary product. -/
theorem exists_graph_cycle_pullback {X Y : Variety} (f : X.toOver ⟶ Y.toOver) (r n : ℕ)
    (hX : r + n = 2 * X.complexDimension) :
    ∃ z : RationalDimensionCycle (nativeProduct Y X) Y.complexDimension,
      rationalGradedCycleAction (nativeProductFst Y X) (nativeProductSnd Y X)
        Y.complexDimension r r n (by rw [nativeProduct_dim]; omega) hX z = pullback f r := by
  let P := nativeProduct Y X
  let p := nativeProductFst Y X
  let q := nativeProductSnd Y X
  let j : X.toOver ⟶ P.toOver := lift f (𝟙 X.toOver)
  let c := Y.complexDimension
  let u := Cycles.Functoriality.UnitCap.cohomologyUnit X
  have hp : j ≫ p = f := lift_fst _ _
  have hq : j ≫ q = 𝟙 X.toOver := lift_snd _ _
  have hd : P.complexDimension = c + X.complexDimension := nativeProduct_dim Y X
  have hd' : (nativeProduct Y X).complexDimension = Y.complexDimension + X.complexDimension := nativeProduct_dim Y X
  have hu : u ∈ X.geometricAlgebraicClasses 0 := by
    refine ⟨Finsupp.single (Cycles.Functoriality.Support.Construction.fullCycleSupport X) 1, ?_⟩
    simp only [Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety.geometricCycleClassMap_single,
      one_smul, Cycles.Functoriality.SupportClass.Construction.fullCycleSupport_geometricCycleClass, u]
  let J := Cycles.Functoriality.UnitCap.cohomologyPushforward j (projectiveMap_isProper j) 0 c (by omega)
  have hJ : J u ∈ P.geometricAlgebraicClasses c := by
    apply CycleOperations.CM.Construction.rational_pushforward_algebraic
      Cycles.Functoriality.DimensionPreserving.Construction.cycleClass_proper_pushforward
    exact hu
  obtain ⟨z, hz⟩ := hJ
  have hz' : P.rationalCycleClass c z = pushforward j 0 (c + c) (r + n) (by omega) (by omega) u := by
    rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
    exact hz.trans (DFunLike.congr_fun
      (evenPushforward_eq_native j (projectiveMap_isProper j) 0 c (r + n) (by omega) (by omega) (by omega)) u)
  refine ⟨z, ?_⟩
  apply LinearMap.ext
  intro a
  change pushforward q (c + c + r) r n (by omega) hX
      (singularCohomologyCup (TopCat.of P.analyticSpace) (c + c) r (P.rationalCycleClass c z) (pullback p r a)) = _
  rw [hz', ← pushforward_cup_pullback j 0 (c + c) r n (by omega) (by omega) (by omega) (by omega),
    pushforward_comp_eval, hq, pullback_comp_eval, hp, pushforward_id_cast X _ _ _ (Nat.zero_add r)]
  exact cohomologyCupUnit_cup (TopCat.toSSet.obj (TopCat.of X.analyticSpace)) (pullback f r a)

#print axioms exists_graph_cycle_pullback

end

end Mumford.Betti
