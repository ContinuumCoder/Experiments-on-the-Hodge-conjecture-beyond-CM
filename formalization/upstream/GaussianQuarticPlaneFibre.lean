import Mumford.GaussianMonicPlaneCoordinates
import Mumford.LocalizedRootPrincipalQuotient
import MumfordUpstream.GaussianQuarticLineProjection
import MumfordUpstream.GaussianFixedRationalConnectivity

/-! The actual fibres of the branch-line projection are affine double
planes with the inherited marked boundary removed. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open AlgebraicGeometry CategoryTheory Limits
open Mumford.Betti Mumford.Cubic Mumford.DoubleSolid Mumford.QuadraticCover Mumford.PolynomialParameter
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open MvPolynomial
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev A := MvPolynomial (Fin 3) ℂ
private abbrev l (p : IncidenceIndex → ℂ) := p (.inl 0)
private abbrev r (p : IncidenceIndex → ℂ) := p (.inr 0)

private abbrev chart (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (c s : ℂ) :=
  FixedQuarticMarkedChart p hp c s

abbrev gaussianQuarticPlaneRadicand
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (c s t : ℂ) : MonicPlaneCoordinates :=
  monicPlaneRestriction (l p) (r p) t (gaussianQuarticChartRadicand p hp c s)

abbrev gaussianQuarticPlaneDenominator (p : IncidenceIndex → ℂ) (s t : ℂ) : MonicPlaneCoordinates :=
  monicPlaneRestriction (l p) (r p) t (gaussianFixedQuarticDenominator p s)

def gaussianQuarticPlaneResidual (p : IncidenceIndex → ℂ) (c s t : ℂ) : MonicPlaneCoordinates :=
  C (c^2*s) * (∏ i ∈ (Finset.univ : Finset (Fin 4)).erase 0,
    monicPlaneRestriction (l p) (r p) t (monicIncidencePolynomial (p (.inl i)))) +
  C ((s-1)*t) * ∏ i ∈ (Finset.univ : Finset (Fin 4)).erase 0,
    monicPlaneRestriction (l p) (r p) t (monicIncidencePolynomial (p (.inr i)))

/-- The actual plane fibre branches on the fixed line together with
the residual cubic. -/
theorem gaussianQuarticPlaneRadicand_factor (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (c s t : ℂ) :
    gaussianQuarticPlaneRadicand p hp c s t =
      C (c*s*(s-1)) * X 1 * gaussianQuarticPlaneResidual p c s t := by
  let f := monicPlaneRestriction (l p) (r p) t
  have hr : r p ≠ l p := hp.ne (by decide)
  have hC (z : ℂ) : f (C z) = C z := f.commutes z
  change f (C (c*s*(s-1)) * quarticOnMonicChart _ _) = _
  rw [quarticOnMonicChart_incidence]
  simp only [map_mul f, map_add f, hC, monicIncidenceProduct, map_prod]
  have hL : f (monicIncidencePolynomial (l p)) = X 1 := monicPlaneRestriction_left _ _ _
  have hR : f (monicIncidencePolynomial (r p)) = C t * X 1 := monicPlaneRestriction_right _ _ _ hr
  rw [← Finset.mul_prod_erase Finset.univ (fun i => f (monicIncidencePolynomial (p (.inl i))))
      (Finset.mem_univ (0 : Fin 4)),
    ← Finset.mul_prod_erase Finset.univ (fun i => f (monicIncidencePolynomial (p (.inr i))))
      (Finset.mem_univ (0 : Fin 4)), hL, hR, gaussianQuarticPlaneResidual, C_mul]
  dsimp only [f]
  simp only [map_mul, map_sub, map_one, map_pow]
  ring

theorem equationIdeal_ratio {R : Type} [CommRing R] [Algebra ℂ R]
    (z x y : R) (t : ℂ) (hX : IsUnit x) (hz : z * x = y) :
    equationIdeal z t = principalIdeal (y - algebraMap ℂ R t * x) := by
  let w := z - algebraMap ℂ R t
  let U := hX.unit
  have hU : (U : R) = x := hX.unit_spec
  have hW : w * (U : R) = y - algebraMap ℂ R t * x := by
    change (z - algebraMap ℂ R t) * (U : R) = _
    rw [hU, sub_mul, hz]
  change Ideal.span {w} = Ideal.span {y - algebraMap ℂ R t * x}
  rw [← hW]
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    refine ⟨(↑U⁻¹ : R), ?_⟩
    rw [mul_assoc, U.mul_inv, mul_one]
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _

private theorem map_monicPlaneEquation {R : Type} [CommRing R] [Algebra A R] [Algebra ℂ R]
    [IsScalarTower ℂ A R] (l r t : ℂ) :
    algebraMap A R (monicPlaneEquation l r t) =
      algebraMap A R (monicIncidencePolynomial r) -
        algebraMap ℂ R t * algebraMap A R (monicIncidencePolynomial l) := by
  simp only [monicPlaneEquation, map_sub, map_mul]
  have hC : algebraMap A R (C t) = algebraMap ℂ R t :=
    (IsScalarTower.algebraMap_apply ℂ A R t).symm
  rw [hC]

set_option maxHeartbeats 4000000 in
private theorem equationIdeal_lineCoordinate (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (c s t : ℂ) :
    equationIdeal (gaussianQuarticLineCoordinate p hp c s) t =
      principalIdeal (algebraMap A (chart p hp c s) (monicPlaneEquation (l p) (r p) t)) := by
  let R := chart p hp c s
  let x := algebraMap A R (monicIncidencePolynomial (l p))
  let y := algebraMap A R (monicIncidencePolynomial (r p))
  let u := gaussianQuarticLineCoordinate p hp c s
  have h := equationIdeal_ratio u x y t
    (gaussianQuarticFirstBranch_isUnit p hp c s) (gaussianQuarticLineCoordinate_mul_branch p hp c s)
  exact h.trans (congrArg (fun v : R => principalIdeal v) (map_monicPlaneEquation (R := R) (l p) (r p) t).symm)

/-- The affine coordinate ring of a fibre is the quadratic algebra of
the plane equation after substitution and localization. -/
def gaussianQuarticPlaneFibreEquiv (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (c s t : ℂ) :
    FibreRing (gaussianQuarticLineCoordinate p hp c s) t ≃ₐ[ℂ]
      LocalizedRootAlgebra (gaussianQuarticPlaneRadicand p hp c s t) (gaussianQuarticPlaneDenominator p s t) := by
  let a := gaussianQuarticChartRadicand p hp c s
  let d := gaussianFixedQuarticDenominator p s
  let u := monicPlaneEquation (l p) (r p) t
  have hlr : r p ≠ l p := hp.ne (by decide)
  let E := monicPlaneCoordinateEquiv (l p) (r p) t hlr
  have hA : E (principalQuotientMap ℂ u a) = gaussianQuarticPlaneRadicand p hp c s t :=
    monicPlaneCoordinateEquiv_quotientMap (l p) (r p) t hlr a
  have hD : E (principalQuotientMap ℂ u d) = gaussianQuarticPlaneDenominator p s t :=
    monicPlaneCoordinateEquiv_quotientMap (l p) (r p) t hlr d
  refine (Ideal.quotientEquivAlgOfEq ℂ (equationIdeal_lineCoordinate p hp c s t)).trans
    ((localizedRootPrincipalQuotient a d u).trans ?_)
  change LocalizedRootAlgebra (principalQuotientMap ℂ u a) (principalQuotientMap ℂ u d) ≃ₐ[ℂ]
    LocalizedRootAlgebra (gaussianQuarticPlaneRadicand p hp c s t) (gaussianQuarticPlaneDenominator p s t)
  rw [← hA, ← hD]
  exact localizedRootCongr E (principalQuotientMap ℂ u a) (principalQuotientMap ℂ u d)

/-- Computing an affine polynomial projection after the open chart
embedding gives the ordinary affine quotient fibre. -/
def affineParameterFibreSpecIso {R : Type} [CommRing R] [Algebra ℂ R] (u : R) (t : ℂ) :
    affineSchemeOver ℂ (FibreRing u t) ≅
      actualComplexFibre
        (affineAlgHomOverSpecEquiv ℂ _ _ (Polynomial.aeval u) ≫ finiteParameterChartOver)
        (finiteParameterPoint t) := by
  let j := finiteParameterChartOver.left
  let : IsOpenImmersion j := OAI.PiExponent.ProjectiveLine.chartMap_isOpenImmersion ℂ false
  let b := Spec.map (CommRingCat.ofHom (Polynomial.aeval t : ℂ[X] →ₐ[ℂ] ℂ).toRingHom)
  have hMono : IsPullback b (𝟙 _) j (b ≫ j) :=
    IsPullback.of_vert_isIso_mono ⟨(Category.id_comp _).symm⟩
  have h := (specialization_isPullback u t).paste_vert hMono
  rw [Category.comp_id] at h
  let h' : IsPullback (Spec.map (CommRingCat.ofHom (specialization u t).toRingHom))
      (affineSchemeOver ℂ (FibreRing u t)).hom
      (affineAlgHomOverSpecEquiv ℂ _ _ (Polynomial.aeval u) ≫ finiteParameterChartOver).left
      (finiteParameterPoint t).left := h
  exact Over.isoMk h'.isoPullback h'.isoPullback_hom_snd

/-- The coordinate comparison is an isomorphism over `ℂ` on the
scheme-theoretic fibre over the actual parameter point. -/
def gaussianQuarticPlaneFibreIso (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (c s t : ℂ) :
    affineSchemeOver ℂ
        (LocalizedRootAlgebra (gaussianQuarticPlaneRadicand p hp c s t) (gaussianQuarticPlaneDenominator p s t)) ≅
      actualComplexFibre (gaussianQuarticLineProjection p hp c s) (finiteParameterPoint t) :=
  (affineIsoOfAlgEquiv (gaussianQuarticPlaneFibreEquiv p hp c s t).symm).trans
    (affineParameterFibreSpecIso (gaussianQuarticLineCoordinate p hp c s) t)

#print axioms gaussianQuarticPlaneFibreIso
#print axioms gaussianQuarticPlaneRadicand_factor

end
end MumfordUpstream.GaussianWeierstrassScheme
