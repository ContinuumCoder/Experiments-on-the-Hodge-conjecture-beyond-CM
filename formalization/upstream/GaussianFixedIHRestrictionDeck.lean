import MumfordUpstream.GaussianFixedTateQuotient
import MumfordUpstream.GaussianFixedRegularSign
import MumfordUpstream.CubicAlgebraicRegularIHSign

/-! The exact linear equivariance required in the Gaussian Hodge
quotient, obtained from the actual covering signs on the two opens. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open CategoryTheory Set
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAmbientTopology
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev Q := ModuleCat.of ℚ ℚ

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (r : RootParameterCharacter)

private abbrev q : CubicPlaneParameter := ((branchPlaneRows p).entries,rootCubicParameter r)
variable (hJ : cubicProjectiveJacobianLocus (coefficients (q p r).rows (q p r).2) =
  range (movingSectionAmbientPoint (q p r).rows (q p r).2))

private abbrev T := schemeComplexPointsFunctor.obj (originalGaussianFibreOver p r)
private abbrev U := schemeComplexPointsFunctor.obj (movingCubicRegularOver (q p r) hJ)
private abbrev a : T p r ⟶ T p r := schemeComplexPointsFunctor.map (originalGaussianFibreSignOver p r)
private abbrev k : T p r ⟶ U p r hJ := schemeComplexPointsFunctor.map (gaussianFixedMarkedToRegular p hp r hJ)
private abbrev s : U p r hJ ⟶ U p r hJ := (TopCat.isoOfHomeo (movingCubicRegularSignHomeomorph (q p r) hJ)).hom

private theorem sign_topological_square : a p r ≫ k p hp r hJ = k p hp r hJ ≫ s p r hJ := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  exact gaussianFixedMarkedToRegular_sign p hp r hJ x

theorem gaussianFixedIHRestriction_deck :
    (gaussianFixedIHRestriction p hp r hJ).comp (cubicFamilyIH4Sign (q p r)).toLinearMap =
      ((Functor.singularCohomologyPullback Q (a p r) 4).hom).comp (gaussianFixedIHRestriction p hp r hJ) := by
  let b := cubicIH4ToAlgebraicRegularBetti (q p r) hJ
  let d := Functor.singularCohomologyPullback Q (a p r) 4
  let c := Functor.singularCohomologyPullback Q (s p r hJ) 4
  let f := Functor.singularCohomologyPullback Q (k p hp r hJ) 4
  have h : c ≫ f = f ≫ d := by
    show Functor.singularCohomologyPullback Q (s p r hJ) 4 ≫ Functor.singularCohomologyPullback Q (k p hp r hJ) 4 =
      Functor.singularCohomologyPullback Q (k p hp r hJ) 4 ≫ Functor.singularCohomologyPullback Q (a p r) 4
    rw [← Functor.singularCohomologyPullback_comp, ← Functor.singularCohomologyPullback_comp, sign_topological_square]
  apply LinearMap.ext
  intro x
  change f (b (cubicFamilyIH4Sign (q p r) x)) = d (f (b x))
  rw [cubicIH4ToAlgebraicRegularBetti_sign]
  exact ConcreteCategory.congr_hom h (b x)

#print axioms gaussianFixedIHRestriction_deck

end
end MumfordUpstream.GaussianCompactCubicChart
