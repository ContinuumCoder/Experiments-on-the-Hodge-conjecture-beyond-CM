import MumfordUpstream.CurveCorrespondence
import MumfordUpstream.BettiPushforwardComposition
import MumfordUpstream.BettiProjectionFormula
import OAI.AlgebraicGeometry.Cycles.Functoriality.DimensionPreserving
import OAI.AlgebraicGeometry.CycleClass.Thom.GeometricTrace

/-! # A literal compactification computes the compact curve action -/

namespace MumfordUpstream.CurveCorrespondenceCompactification

open CategoryTheory AlgebraicGeometry OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Cycles.Functoriality
open Products.CupCohomology Products.CupCohomologyAlgebra
open Mumford.Betti

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private abbrev cup (V : Variety) (p q : ℕ) :=
  singularCohomologyCup (R := ℚ) (TopCat.of V.analyticSpace) p q

private theorem swap_odd_even (V : Variety) (c : ℕ) (x : V.rationalCohomology 1)
    (z : V.rationalCohomology (c + c)) :
    cup V (c + c) 1 z x =
      cohomologyCast (TopCat.toSSet.obj (TopCat.of V.analyticSpace)) (ModuleCat.of ℚ ℚ)
        (Nat.add_comm 1 (c+c)) (cup V 1 (c+c) x z) := by
  have h := Products.CupGradedCommutativity.singularCohomologyCup_graded_comm
    (TopCat.of V.analyticSpace) z x
  have hs : (-1 : ℚ) ^ ((c+c) * 1) = 1 := by
    rw [mul_one, ← two_mul, pow_mul]
    norm_num
  rw [hs, one_smul] at h
  exact h

private theorem swap_odd_four (V : Variety) (x : V.rationalCohomology 1) (z : V.rationalCohomology 4) :
    cup V 4 1 z x = cup V 1 4 x z := swap_odd_even V 2 x z

private theorem swap_odd_six (V : Variety) (x : V.rationalCohomology 1) (z : V.rationalCohomology 6) :
    cup V 6 1 z x = cup V 1 6 x z := swap_odd_even V 3 x z

/-- If the horizontal compact kernel is the literal proper push of a surface
cycle on a smooth projective fivefold, its degree-five action is the proper
push of cup with that surface cycle. The formula has no normalization factor. -/
theorem compact_action_of_proper_cycle_push {C X R : Variety} (Z : CurveCorrespondence C X)
    (hR : R.complexDimension = 5) (f : R.toOver ⟶ Z.product.toOver) (hf : IsProper f.left)
    (D : RationalDimensionCycle R 2)
    (hD : Z.cycle = UnitCap.cyclePushforward f hf 2 3 (by simp [Z.productDimension, hR]) D)
    (a : C.rationalCohomology 1) :
    Z.forward a = pushforward (f ≫ Z.second) 5 5 5 (by simp [hR]) (by simp [Z.targetDimension])
      (cup R 1 4 (pullback (f ≫ Z.first) 1 a) (R.rationalCycleClass 2 D)) := by
  let P := Z.product
  let z := R.rationalCycleClass 2 D
  have hP : Z.product.complexDimension = 6 := Z.productDimension
  have hX : X.complexDimension = 5 := Z.targetDimension
  have hcl : P.rationalCycleClass 3 Z.cycle =
      pushforward f 4 6 6 (by omega) (by omega) z := by
    change Z.product.rationalCycleClass 3 Z.cycle = _
    rw [hD]
    rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
    rw [DimensionPreserving.Construction.cycleClass_proper_pushforward,
      ← CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
    exact DFunLike.congr_fun (Mumford.GeometricCorrespondences.evenPushforward_eq_native
      f hf 2 3 6 (by omega) (by omega) (by omega)) z
  change pushforward Z.second 7 5 5 (by omega) (by omega)
    (cup P 1 6 (pullback Z.first 1 a) (P.rationalCycleClass 3 Z.cycle)) = _
  rw [← swap_odd_six, hcl,
    ← pushforward_cup_pullback f 4 6 1 5 (by omega) (by omega) (by omega) (by omega),
    pushforward_comp_eval, pullback_comp_eval, swap_odd_four]

#print axioms compact_action_of_proper_cycle_push

end

end MumfordUpstream.CurveCorrespondenceCompactification
