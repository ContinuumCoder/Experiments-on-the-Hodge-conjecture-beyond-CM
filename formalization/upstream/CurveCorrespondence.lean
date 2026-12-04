import MumfordUpstream.BettiPushforward
import OAI.AlgebraicGeometry.CycleClass.Geometric.Span
import OAI.AlgebraicTopology.Products.CupGradedCommutativity
import Mathlib.Tactic.NormNum

/-! # Transposition of curve correspondences

The kernel is an actual rational algebraic cycle of codimension three on
the product of a curve with a fivefold. Its two actions use the same cycle
class and the actual scheme projections.
-/

namespace Mumford.Betti

open CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicTopology.Products
open OAI.AlgebraicTopology.Products.CupCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- A curve-to-fivefold cycle with the smooth projective product and its
two scheme projections. -/
structure CurveCorrespondence (C X : Variety) where
  curveDimension : C.complexDimension = 1
  targetDimension : X.complexDimension = 5
  product : Variety
  first : product.toOver ⟶ C.toOver
  second : product.toOver ⟶ X.toOver
  isProduct : IsLimit (BinaryFan.mk first second)
  productDimension : product.complexDimension = 6
  cycle : RationalDimensionCycle product 3

namespace CurveCorrespondence

variable {C X : Variety} (Z : CurveCorrespondence C X)

def forward : C.rationalCohomology 1 →ₗ[ℚ] X.rationalCohomology 5 :=
  (pushforward Z.second 7 5 5 (by simp [Z.productDimension]) (by simp [Z.targetDimension])).comp
    (((singularCohomologyCup (R := ℚ) (TopCat.of Z.product.analyticSpace) 1 6).flip
      (Z.product.rationalCycleClass 3 Z.cycle)).comp (pullback Z.first 1))

def transpose : X.rationalCohomology 5 →ₗ[ℚ] C.rationalCohomology 1 :=
  (pushforward Z.first 11 1 1 (by simp [Z.productDimension]) (by simp [Z.curveDimension])).comp
    ((singularCohomologyCup (R := ℚ) (TopCat.of Z.product.analyticSpace) 6 5
      (Z.product.rationalCycleClass 3 Z.cycle)).comp (pullback Z.second 5))

private theorem pairing_product (Q : Variety) (hQ : Q.complexDimension = 6)
    (a : Q.rationalCohomology 1) (c : Q.rationalCohomology 6) (b : Q.rationalCohomology 5) :
    pairing Q 7 5 (by simp [hQ])
      (singularCohomologyCup (R := ℚ) (TopCat.of Q.analyticSpace) 1 6 a c) b =
      -pairing Q 11 1 (by simp [hQ])
        (singularCohomologyCup (R := ℚ) (TopCat.of Q.analyticSpace) 6 5 c b) a := by
  rw [pairing_eq_evaluate_cup, pairing_eq_evaluate_cup]
  have hassoc : singularCohomologyCup (R := ℚ) (TopCat.of Q.analyticSpace) 7 5
      (singularCohomologyCup (R := ℚ) (TopCat.of Q.analyticSpace) 1 6 a c) b =
      singularCohomologyCup (R := ℚ) (TopCat.of Q.analyticSpace) 1 11 a
        (singularCohomologyCup (R := ℚ) (TopCat.of Q.analyticSpace) 6 5 c b) :=
    CupCohomologyAlgebra.cohomologyCup_assoc (TopCat.toSSet.obj (TopCat.of Q.analyticSpace)) a c b
  have hswap : singularCohomologyCup (R := ℚ) (TopCat.of Q.analyticSpace) 1 11 a
      (singularCohomologyCup (R := ℚ) (TopCat.of Q.analyticSpace) 6 5 c b) =
      -singularCohomologyCup (R := ℚ) (TopCat.of Q.analyticSpace) 11 1
        (singularCohomologyCup (R := ℚ) (TopCat.of Q.analyticSpace) 6 5 c b) a := by
    have h := CupGradedCommutativity.singularCohomologyCup_graded_comm (TopCat.of Q.analyticSpace)
      a (singularCohomologyCup (R := ℚ) (TopCat.of Q.analyticSpace) 6 5 c b)
    norm_num [CupCohomologyAlgebra.cohomologyCast] at h
    exact h
  rw [hassoc, hswap, map_neg, LinearMap.neg_apply]

private theorem pairing_curve_neg_swap (C : Variety) (hC : C.complexDimension = 1)
    (a b : C.rationalCohomology 1) :
    -pairing C 1 1 (by simp [hC]) b a = pairing C 1 1 (by simp [hC]) a b := by
  rw [pairing_eq_evaluate_cup, pairing_eq_evaluate_cup]
  have hswap : singularCohomologyCup (R := ℚ) (TopCat.of C.analyticSpace) 1 1 a b =
      -singularCohomologyCup (R := ℚ) (TopCat.of C.analyticSpace) 1 1 b a := by
    have h := CupGradedCommutativity.singularCohomologyCup_graded_comm (TopCat.of C.analyticSpace) a b
    norm_num [CupCohomologyAlgebra.cohomologyCast] at h
    exact h
  rw [hswap, map_neg, LinearMap.neg_apply]

/-- The transposed cycle is the adjoint for the actual cup pairings on
`H¹` of the curve and `H⁵` of the fivefold. -/
theorem adjoint (a : C.rationalCohomology 1) (b : X.rationalCohomology 5) :
    pairing X 5 5 (by simp [Z.targetDimension]) (Z.forward a) b =
      pairing C 1 1 (by simp [Z.curveDimension]) a (Z.transpose b) := by
  let cl := Z.product.rationalCycleClass 3 Z.cycle
  have hf := pairing_pushforward Z.second 7 5 5 (by simp [Z.productDimension]) (by simp [Z.targetDimension])
    (singularCohomologyCup (R := ℚ) (TopCat.of Z.product.analyticSpace) 1 6 (pullback Z.first 1 a) cl) b
  have ht := pairing_pushforward Z.first 11 1 1 (by simp [Z.productDimension]) (by simp [Z.curveDimension])
    (singularCohomologyCup (R := ℚ) (TopCat.of Z.product.analyticSpace) 6 5 cl (pullback Z.second 5 b)) a
  calc
    _ = pairing Z.product 7 5 (by simp [Z.productDimension])
        (singularCohomologyCup (R := ℚ) (TopCat.of Z.product.analyticSpace) 1 6 (pullback Z.first 1 a) cl)
        (pullback Z.second 5 b) := hf
    _ = -pairing Z.product 11 1 (by simp [Z.productDimension])
        (singularCohomologyCup (R := ℚ) (TopCat.of Z.product.analyticSpace) 6 5 cl (pullback Z.second 5 b))
        (pullback Z.first 1 a) := pairing_product Z.product Z.productDimension _ _ _
    _ = -pairing C 1 1 (by simp [Z.curveDimension]) (Z.transpose b) a := congrArg Neg.neg ht.symm
    _ = _ := pairing_curve_neg_swap C Z.curveDimension a (Z.transpose b)

#print axioms adjoint

end CurveCorrespondence

end

end Mumford.Betti
