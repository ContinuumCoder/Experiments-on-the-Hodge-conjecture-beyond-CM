import MumfordUpstream.CubicMovingRegularSign
import MumfordUpstream.GaussianFixedCubicRestriction

/-! The original Gaussian covering sign agrees with the geometric
involution after the marked immersion in the smooth cubic. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open AlgebraicGeometry CategoryTheory Set
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.GaussianCubicInfinityChart
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAlgebraicAmbient
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (r : RootParameterCharacter)

private abbrev t := rootCubicParameter r
private abbrev q : CubicPlaneParameter := ((branchPlaneRows p).entries,t r)

theorem gaussianFixedMarkedToRegular_sign
    (hJ : cubicProjectiveJacobianLocus (coefficients (q p r).rows (q p r).2) =
      range (movingSectionAmbientPoint (q p r).rows (q p r).2))
    (x : schemeComplexPoints (originalGaussianFibreOver p r)) :
    let k := gaussianFixedMarkedToRegular p hp r hJ
    (x ≫ originalGaussianFibreSignOver p r) ≫ k =
      movingCubicRegularSignHomeomorph (q p r) hJ (x ≫ k) := by
  intro k
  let a := originalGaussianFibreSignOver p r
  let j := movingCubicRegularInclusion (q p r) hJ
  let c := markedCompactCubicOver p (t r)
  let m := fixedMarkedCubicIso p hp r
  let s := movingCubicAlgebraicSign (cubicCoefficientsAt p (t r))
  have hComp : k ≫ j = m.hom ≫ c := gaussianFixedMarkedToRegular_compact p hp r hJ
  have hPoint : (x ≫ a) ≫ (m.hom ≫ c) = (x ≫ (m.hom ≫ c)) ≫ s :=
    originalGaussianFibreCompactPoint_sign p hp (branchPlaneRows_entry_ne_zero p hp 0 2)
      (branchPlaneRows_entry_ne_zero p hp 1 2) (branchPlaneRows_determinantRatio_ne_zero p hp) r x
  exact movingRegularPointSign_of_compact (q p r) hJ k x (x ≫ a)
    ((congrArg ((x ≫ a) ≫ ·) hComp).trans
      (hPoint.trans (congrArg (fun w => (x ≫ w) ≫ s) hComp.symm)))

#print axioms gaussianFixedMarkedToRegular_sign

end
end MumfordUpstream.GaussianCompactCubicChart
