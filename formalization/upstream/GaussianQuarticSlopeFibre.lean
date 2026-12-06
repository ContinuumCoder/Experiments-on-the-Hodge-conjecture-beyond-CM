import Mumford.LocalizedRootScale
import MumfordUpstream.GaussianQuarticConicModel

/-! On the marked double plane, the branch-line coordinate is
invertible. Projection from a branch node is therefore a morphism,
and its affine fibres are the explicitly normalized affine conics. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open AlgebraicGeometry CategoryTheory
open Mumford.Cubic Mumford.DoubleSolid Mumford.QuadraticCover Mumford.PolynomialParameter
open Mumford.Betti
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open MvPolynomial
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

private abbrev l (p : IncidenceIndex → ℂ) := p (.inl 0)
private abbrev r (p : IncidenceIndex → ℂ) := p (.inr 0)

abbrev GaussianQuarticMarkedPlane (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (c s t : ℂ) :=
  LocalizedRootAlgebra (gaussianQuarticPlaneRadicand p hp c s t) (gaussianQuarticPlaneDenominator p s t)

private theorem branchCoordinate_dvd_planeDenominator (p : IncidenceIndex → ℂ) (s t : ℂ) :
    X 1 ∣ gaussianQuarticPlaneDenominator p s t := by
  have h := map_dvd (monicPlaneRestriction (l p) (r p) t) (gaussianQuarticFirstBranch_dvd_denominator p s)
  rwa [monicPlaneRestriction_left] at h

private theorem branchCoordinate_plane_isUnit (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (c s t : ℂ) : IsUnit (algebraMap MonicPlaneCoordinates (GaussianQuarticMarkedPlane p hp c s t) (X 1)) :=
  isUnit_of_dvd_unit (map_dvd _ (branchCoordinate_dvd_planeDenominator p s t)) (localizedBase_isUnit _ _)

def gaussianQuarticSlopeCoordinate (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (c s t y : ℂ) : GaussianQuarticMarkedPlane p hp c s t :=
  algebraMap MonicPlaneCoordinates _ (X 0 - C (l p+r p+y)) *
    (↑((branchCoordinate_plane_isUnit p hp c s t).unit⁻¹) : GaussianQuarticMarkedPlane p hp c s t)

theorem gaussianQuarticSlopeCoordinate_mul_branch (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (c s t y : ℂ) :
    gaussianQuarticSlopeCoordinate p hp c s t y * algebraMap MonicPlaneCoordinates _ (X 1) =
      algebraMap MonicPlaneCoordinates _ (X 0 - C (l p+r p+y)) := by
  let U := (branchCoordinate_plane_isUnit p hp c s t).unit
  have hU : (↑U : GaussianQuarticMarkedPlane p hp c s t) =
    algebraMap MonicPlaneCoordinates _ (X 1) := (branchCoordinate_plane_isUnit p hp c s t).unit_spec
  have hInv : (↑U⁻¹ : GaussianQuarticMarkedPlane p hp c s t) * algebraMap MonicPlaneCoordinates _ (X 1) = 1 :=
    (congrArg (fun v : GaussianQuarticMarkedPlane p hp c s t => (↑U⁻¹ : GaussianQuarticMarkedPlane p hp c s t) * v)
      hU.symm).trans U.inv_mul
  rw [gaussianQuarticSlopeCoordinate, mul_assoc, hInv, mul_one]

def gaussianQuarticSlopeProjection (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (c s t y : ℂ) :
    affineSchemeOver ℂ (GaussianQuarticMarkedPlane p hp c s t) ⟶ compactPeriodParameterLine :=
  affineAlgHomOverSpecEquiv ℂ _ _ (Polynomial.aeval (gaussianQuarticSlopeCoordinate p hp c s t y)) ≫
    finiteParameterChartOver

abbrev gaussianQuarticSlopeDenominator (p : IncidenceIndex → ℂ) (s t y u : ℂ) : ℂ[X] :=
  affineSlopeLineRestriction (l p+r p+y) u (gaussianQuarticPlaneDenominator p s t)

def gaussianQuarticSlopeRadicand (p : IncidenceIndex → ℂ) (c s t y u : ℂ) : ℂ[X] :=
  Polynomial.C (c*s*(s-1)) * (gaussianQuarticConicPolynomial p c s t y).map (Polynomial.evalRingHom u)

private theorem gaussianQuarticSlopeLine_factor (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (c s t y u : ℂ)
    (hy : eval ![l p+r p+y,0] (gaussianQuarticPlaneResidual p c s t) = 0) :
    affineSlopeLineRestriction (l p+r p+y) u (gaussianQuarticPlaneRadicand p hp c s t) =
      Polynomial.X ^ 2 * gaussianQuarticSlopeRadicand p c s t y u := by
  rw [affineSlopeLineRestriction_eq_map_affineNodeSlope, gaussianQuarticConic_radicand p hp c s t y hy]
  simp only [gaussianQuarticSlopeRadicand, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
  rw [show Polynomial.evalRingHom u (Polynomial.C (c*s*(s-1))) = c*s*(s-1) from Polynomial.eval_C]
  ring

private theorem map_slopeLineEquation {R : Type} [CommRing R] [Algebra MonicPlaneCoordinates R]
    [Algebra ℂ R] [IsScalarTower ℂ MonicPlaneCoordinates R] (y u : ℂ) :
    algebraMap MonicPlaneCoordinates R (affineSlopeLineEquation y u) =
      algebraMap MonicPlaneCoordinates R (X 0 - C y) -
        algebraMap ℂ R u * algebraMap MonicPlaneCoordinates R (X 1) := by
  simp only [affineSlopeLineEquation, map_sub, map_mul,
    show algebraMap MonicPlaneCoordinates R (C u) = algebraMap ℂ R u from
      (IsScalarTower.algebraMap_apply ℂ MonicPlaneCoordinates R u).symm]

set_option maxHeartbeats 7000000 in
private theorem equationIdeal_slopeCoordinate (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (c s t y u : ℂ) :
    equationIdeal (gaussianQuarticSlopeCoordinate p hp c s t y) u =
      principalIdeal (algebraMap MonicPlaneCoordinates (GaussianQuarticMarkedPlane p hp c s t)
        (affineSlopeLineEquation (l p+r p+y) u)) := by
  let R := GaussianQuarticMarkedPlane p hp c s t
  let x := algebraMap MonicPlaneCoordinates R (X 1)
  let y' := algebraMap MonicPlaneCoordinates R (X 0 - C (l p+r p+y))
  let z := gaussianQuarticSlopeCoordinate p hp c s t y
  have H := equationIdeal_ratio z x y' u (branchCoordinate_plane_isUnit p hp c s t)
    (gaussianQuarticSlopeCoordinate_mul_branch p hp c s t y)
  exact H.trans (congrArg (fun v : R => principalIdeal v) (map_slopeLineEquation (R := R) (l p+r p+y) u).symm)

/-- The affine scheme-theoretic slope fibre is the conic with its
inherited principal boundary removed. -/
def gaussianQuarticSlopeFibreIso (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (c s t y u : ℂ)
    (hy : eval ![l p+r p+y,0] (gaussianQuarticPlaneResidual p c s t) = 0) :
    affineSchemeOver ℂ
      (LocalizedRootAlgebra (gaussianQuarticSlopeRadicand p c s t y u) (gaussianQuarticSlopeDenominator p s t y u))
      ≅ actualComplexFibre (gaussianQuarticSlopeProjection p hp c s t y) (finiteParameterPoint u) := by
  let a := gaussianQuarticPlaneRadicand p hp c s t
  let d := gaussianQuarticPlaneDenominator p s t
  let v := affineSlopeLineEquation (l p+r p+y) u
  let E := affineSlopeLineEquiv (l p+r p+y) u
  let F := affineSlopeLineRestriction (l p+r p+y) u
  let b := gaussianQuarticSlopeRadicand p c s t y u
  have hA : E (principalQuotientMap ℂ v a) = F a := affineSlopeLineEquiv_quotientMap _ _ _
  have hD : E (principalQuotientMap ℂ v d) = F d := affineSlopeLineEquiv_quotientMap _ _ _
  have hd : Polynomial.X ∣ F d := by
    have h := map_dvd F (branchCoordinate_dvd_planeDenominator p s t)
    rwa [show F (X 1) = Polynomial.X from aeval_X _ _] at h
  let e₁ : FibreRing (gaussianQuarticSlopeCoordinate p hp c s t y) u ≃ₐ[ℂ]
      LocalizedRootAlgebra (principalQuotientMap ℂ v a) (principalQuotientMap ℂ v d) :=
    (Ideal.quotientEquivAlgOfEq ℂ (equationIdeal_slopeCoordinate p hp c s t y u)).trans
      (localizedRootPrincipalQuotient a d v)
  let e₂ : LocalizedRootAlgebra (principalQuotientMap ℂ v a) (principalQuotientMap ℂ v d) ≃ₐ[ℂ]
      LocalizedRootAlgebra (F a) (F d) := by
    rw [← hA, ← hD]
    exact localizedRootCongr E _ _
  let e₃ := localizedRootScale (K := ℂ) (F a) b (F d) Polynomial.X
    (gaussianQuarticSlopeLine_factor p hp c s t y u hy) hd
  exact (affineIsoOfAlgEquiv (e₁.trans (e₂.trans e₃)).symm).trans
    (affineParameterFibreSpecIso (gaussianQuarticSlopeCoordinate p hp c s t y) u)

#print axioms gaussianQuarticSlopeFibreIso

end
end MumfordUpstream.GaussianWeierstrassScheme
