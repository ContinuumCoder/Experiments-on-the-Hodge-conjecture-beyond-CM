import OAI.AlgebraicTopology.DeRham.Comparison.RationalHodgeClasses
import MumfordUpstream.GaussianFixedCubicRestriction
import MumfordUpstream.GaussianCompactFibrePointSign
import Mumford.OddHodgeQuotientLift

/-! The actual degree-four quotient of a Gaussian fibre has Hodge
lifts once the certified cubic has odd type (2,2). -/

namespace MumfordUpstream.GaussianCompactCubicChart

open AlgebraicGeometry CategoryTheory Limits Set
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.Betti
open Mumford (oddRestrictionQuotient hodge_surjects_onto_odd_restrictionImage)
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAlgebraicAmbient
open MumfordUpstream.CubicAlgebraicDivisorGlobal
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev H4 (X : CS) := Basic.singularCohomology Q (schemeComplexPointsFunctor.obj X) 4
private abbrev res {X Y : CS} (f : X ⟶ Y) : H4 Y →ₗ[ℚ] H4 X :=
  (Functor.singularCohomologyPullback Q (schemeComplexPointsFunctor.map f) 4).hom

private theorem res_comp {X Y Z : CS} (f : X ⟶ Y) (g : Y ⟶ Z) :
    res (f ≫ g) = (res f).comp (res g) := by
  simp only [res,Functor.map_comp,Functor.singularCohomologyPullback_comp,ModuleCat.hom_comp]

private theorem res_involution {X : CS} (d : X ⟶ X) (hd : d ≫ d = 𝟙 X) :
    (res d).comp (res d) = LinearMap.id := by
  rw [← res_comp,hd]
  unfold res
  rw [schemeComplexPointsFunctor.map_id,Functor.singularCohomologyPullback_id]
  rfl

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (r : RootParameterCharacter)

private abbrev t := rootCubicParameter r
private abbrev q : CubicPlaneParameter := ((branchPlaneRows p).entries,t r)
private abbrev A := cubicCoefficientsAt p (t r)
private abbrev T := originalGaussianFibreOver p r
private abbrev σ := originalGaussianFibreSignOver p r

variable (hJ : cubicProjectiveJacobianLocus (coefficients (q p r).rows (q p r).2) =
  range (movingSectionAmbientPoint (q p r).rows (q p r).2))

abbrev gaussianFixedIHRestriction : cubicFamilyIntersectionCohomology (q p r) 4 →ₗ[ℚ] H4 (T p r) :=
  (res (gaussianFixedMarkedToRegular p hp r hJ)).comp (cubicIH4ToAlgebraicRegularBetti (q p r) hJ).hom

/-- The two natural Hodge-structure inputs are the strict restriction on
weight four from the smooth compact model, and compatibility of the
intersection-cohomology restriction with Hodge classes on the smooth
open. The odd lift and passage to the image quotient are checked here. -/
theorem gaussianFixedOddQuotient_hodgeLifts
    (decomp : IsolatedFourfoldDecompositionImage)
    (hZ : IsIntegral (cubicDivisorScheme (A p r)))
    (hT : IsIntegral (T p r).left) (hAff : IsAffine (T p r).left)
    (W : Variety) (hW : W.complexDimension = 4) (v : T p r ⟶ W.toOver) [IsOpenImmersion v.left]
    (d : W.toOver ⟶ W.toOver) (hd : d ≫ d = 𝟙 _) (hv : σ p r ≫ v = v ≫ d)
    (hDeck : (gaussianFixedIHRestriction p hp r hJ).comp (cubicFamilyIH4Sign (q p r)).toLinearMap =
      (res (σ p r)).comp (gaussianFixedIHRestriction p hp r hJ))
    (C : Pure (cubicFamilyIntersectionCohomology (q p r) 4) 4)
    (hType : ∀ x, cubicFamilyIH4Sign (q p r) x = -x → x ∈ C.hodgeClasses 2)
    (middleLowestWeight : Submodule ℚ (H4 (T p r)))
    (hPreserve : ∀ x ∈ C.hodgeClasses 2,
      gaussianFixedIHRestriction p hp r hJ x ∈ middleLowestWeight)
    (hStrict : (res v).range ⊓ middleLowestWeight ≤ (W.rationalHodgeClasses 2).map (res v)) :
    (W.rationalHodgeClasses 2).map (oddRestrictionQuotient (res d) (res v)) = ⊤ := by
  have hA : (res v).comp (res d) = (res (σ p r)).comp (res v) := by
    rw [← res_comp,← res_comp,hv]
  have hB : (cubicFamilyIH4Sign (q p r)).toLinearMap.comp (cubicFamilyIH4Sign (q p r)).toLinearMap =
      LinearMap.id := LinearMap.ext (cubicFamilyIH4Sign_involutive (q p r))
  have hImage : (res v).range ≤ (gaussianFixedIHRestriction p hp r hJ).range :=
    gaussianFixedRestriction_range_le_cubicIH p hp r hJ decomp hZ hT hAff W hW v
  exact hodge_surjects_onto_odd_restrictionImage (res d) (cubicFamilyIH4Sign (q p r)).toLinearMap
    (res (σ p r)) (res v) (gaussianFixedIHRestriction p hp r hJ) (res_involution d hd) hB hA hDeck
    hImage (W.rationalHodgeClasses 2) middleLowestWeight (fun x hx => hPreserve x (hType x hx)) hStrict

#print axioms gaussianFixedOddQuotient_hodgeLifts

end
end MumfordUpstream.GaussianCompactCubicChart
