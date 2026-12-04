import MumfordUpstream.RelativeIntervalSubdivision
import OAI.AlgebraicTopology.Products.SingularReversalHomotopy

/-! Reversing the chosen literal lifts changes the sign of their
closed difference class. -/

namespace MumfordUpstream

open CategoryTheory Opposite Convexity
open Mumford.CyclicPeriodField
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open OAI.AlgebraicTopology.Products
open scoped Simplicial
open scoped OAI.Geometry.Foundations.ConvexStdSimplexMetric.Convexity.StdSimplex

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{0}}

private theorem reversedSimplex_parameter (t : TopCat.I) :
    TopCat.stdSimplexHomeomorphI (SimplexReversal.simplexReversal 1 (TopCat.stdSimplexHomeomorphI.symm t)) =
      affineTimePath 1 0 t := by
  let w := TopCat.stdSimplexHomeomorphI.symm t
  have h1 : w 1 = t.down.val := by
    change (TopCat.stdSimplexHomeomorphI (TopCat.stdSimplexHomeomorphI.symm t)).down.val = _
    rw [Homeomorph.apply_symm_apply]
  have ht := StdSimplex.total_of_fintype (w := w)
  rw [Fin.sum_univ_two,h1] at ht
  apply ULift.ext
  apply Subtype.ext
  change SimplexReversal.simplexReversal 1 w 1 = ((0 : ℝ)-1)*t.down.val+1
  rw [SimplexReversal.simplexReversal_coordinate]
  change w 0 = _
  linarith

private theorem singularSimplexReversal_periodPath (p : TopCat.I ⟶ X) :
    TopCat.toSSetObj₁Equiv
      (SimplexReversal.singularSimplexReversal X 1 (TopCat.toSSetObj₁Equiv.symm p)) =
        affineTimePath 1 0 ≫ p := by
  apply TopCat.ext
  intro t
  change Coefficients.singularSimplicesEquivContinuousMap X 1
    (SimplexReversal.singularSimplexReversal X 1 (TopCat.toSSetObj₁Equiv.symm p))
      (TopCat.stdSimplexHomeomorphI.symm t) = p (affineTimePath 1 0 t)
  rw [SimplexReversal.singularSimplexReversal_continuousMap,ContinuousMap.comp_apply]
  change p (TopCat.stdSimplexHomeomorphI
    (SimplexReversal.simplexReversal 1 (TopCat.stdSimplexHomeomorphI.symm t))) = _
  rw [reversedSimplex_parameter]

theorem periodEdge_affineReverse (p : TopCat.I ⟶ X) :
    (SingularReversalHomotopy.singularScalarReversalChainMap (R := ℚ) X).f 1
      (periodEdge (R := ℚ) p) = -periodEdge (R := ℚ) (affineTimePath 1 0 ≫ p) := by
  rw [periodEdge,SingularReversalHomotopy.singularScalarReversalChainMap_simplex]
  have h := congrArg TopCat.toSSetObj₁Equiv.symm (singularSimplexReversal_periodPath p)
  rw [Equiv.symm_apply_apply] at h
  rw [h]
  norm_num [ReversalSigns.reversalSign,ReversalSigns.reversalExponent,periodEdge]

/-- Literal reversal of both edges of a closed difference changes its
class by a sign. This keeps incoming and outgoing branch rays in the
same convention in the transverse computation. -/
theorem periodPathsDifference_affineReverse (a c : TopCat.I ⟶ X)
    (h₀ : c 0 = a 0) (h₁ : c 1 = a 1) :
    let a' := affineTimePath 1 0 ≫ a
    let c' := affineTimePath 1 0 ≫ c
    ∀ (h₀' : c' 0 = a' 0) (h₁' : c' 1 = a' 1),
      ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a' c' h₀' h₁') =
        -ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁) := by
  intro a' c' h₀' h₁'
  let L := SingularReversalHomotopy.singularScalarReversalChainMap (R := ℚ) X
  let z := periodPathsDifference (R := ℚ) a c h₀ h₁
  let z' := periodPathsDifference (R := ℚ) a' c' h₀' h₁'
  have hCycle : chainCycleMap L 1 z = -z' := by
    apply Subtype.ext
    change L.f 1 (periodEdge (R := ℚ) c - periodEdge (R := ℚ) a) = -(periodEdge (R := ℚ) c' - periodEdge (R := ℚ) a')
    rw [map_sub,periodEdge_affineReverse,periodEdge_affineReverse]
    abel
  have hEq := ConcreteCategory.congr_hom
    (SingularReversalHomotopy.singularScalarReversalChainMap_homologyMap (R := ℚ) X 1)
    (ChainRepresentatives.chainClass _ 1 z)
  change HomologicalComplex.homologyMap L 1 (ChainRepresentatives.chainClass _ 1 z) =
    ChainRepresentatives.chainClass _ 1 z at hEq
  rw [chainClass_naturality,hCycle,map_neg] at hEq
  exact neg_eq_iff_eq_neg.mp hEq

/-- Interchanging the two actual oriented lifts negates their
closed interval difference. -/
theorem periodPathsDifference_swap (a c : TopCat.I ⟶ X)
    (h₀ : c 0 = a 0) (h₁ : c 1 = a 1) :
    ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) c a h₀.symm h₁.symm) =
      -ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁) := by
  rw [← map_neg]
  apply congrArg (ChainRepresentatives.chainClass _ 1)
  apply Subtype.ext
  exact (neg_sub _ _).symm

#print axioms periodPathsDifference_affineReverse
#print axioms periodPathsDifference_swap

end

end MumfordUpstream
