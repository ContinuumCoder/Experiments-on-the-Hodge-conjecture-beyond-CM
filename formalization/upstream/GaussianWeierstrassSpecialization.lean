import Mumford.PolynomialParameterSpecialization
import MumfordUpstream.GaussianCubicOriginalParameter

/-! Specialization at the original Gaussian parameter, before passing
to the quartic equation. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open AlgebraicGeometry CategoryTheory Limits Polynomial Mumford.Cubic Mumford.PolynomialParameter
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.GaussianCompactCubicChart
open MumfordUpstream.GaussianAuxiliaryCurves
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.PiExponent.ProjectiveLine

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev B (p : IncidenceIndex → ℂ) := WeierstrassOpenRing p
private abbrev u (p : IncidenceIndex → ℂ) : B p := weierstrassParameterUnit p

abbrev gaussianFixedEquationIdeal (p : IncidenceIndex → ℂ) (c : ℂ) : Ideal (B p) :=
  equationIdeal (u p) c

abbrev GaussianFixedWeierstrassRing (p : IncidenceIndex → ℂ) (c : ℂ) := FibreRing (u p) c

abbrev gaussianFixedWeierstrassSpecialization (p : IncidenceIndex → ℂ) (c : ℂ) :
    B p →ₐ[ℂ] GaussianFixedWeierstrassRing p c := specialization (u p) c

theorem gaussianFixedWeierstrassSpecialization_parameter (p : IncidenceIndex → ℂ) (c : ℂ) :
    gaussianFixedWeierstrassSpecialization p c (weierstrassParameterUnit p) =
      algebraMap ℂ (GaussianFixedWeierstrassRing p c) c :=
  specialization_parameter (u p) c

theorem gaussianFixedWeierstrass_isPullback_on_finite_chart (p : IncidenceIndex → ℂ) (c : ℂ) :
    IsPullback (Spec.map (CommRingCat.ofHom (gaussianFixedWeierstrassSpecialization p c).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ (GaussianFixedWeierstrassRing p c))))
      (Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := ℂ) (u p)).toRingHom))
      (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c))) :=
  specialization_isPullback (u p) c

private theorem gaussianFixedWeierstrass_isPullback (p : IncidenceIndex → ℂ) (r : RootParameterCharacter) :
    let c := rootOriginalCharacter r puncturedParameterCoordinate
    IsPullback (Spec.map (CommRingCat.ofHom (gaussianFixedWeierstrassSpecialization p c).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ (GaussianFixedWeierstrassRing p c))))
      (gaussianWeierstrassParameter p).left (gaussianOriginalParameterPoint r) := by
  intro c
  let : IsOpenImmersion finiteParameterChartOver.left := chartMap_isOpenImmersion ℂ false
  rw [gaussianOriginalParameterPoint_eq_finite, gaussianWeierstrassParameter, unitParameterMorphism_eq_finite,
    Over.comp_left,affineAlgHomOverSpecEquiv_left]
  change IsPullback _ _
    (Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := ℂ) (u p)).toRingHom) ≫ finiteParameterChartOver.left)
    (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c)) ≫ finiteParameterChartOver.left)
  exact pullback_comp_mono (gaussianFixedWeierstrass_isPullback_on_finite_chart p c) finiteParameterChartOver.left

def gaussianFixedWeierstrassFibreIso (p : IncidenceIndex → ℂ) (r : RootParameterCharacter) :
    Spec (.of (GaussianFixedWeierstrassRing p (rootOriginalCharacter r puncturedParameterCoordinate))) ≅
      originalGaussianFibre p r :=
  (gaussianFixedWeierstrass_isPullback p r).isoIsPullback _ _ (originalGaussianFibre_isPullback p r)

theorem gaussianFixedWeierstrassFibreIso_structure (p : IncidenceIndex → ℂ) (r : RootParameterCharacter) :
    (gaussianFixedWeierstrassFibreIso p r).hom ≫ pullback.snd _ _ =
      (affineSchemeOver ℂ (GaussianFixedWeierstrassRing p (rootOriginalCharacter r puncturedParameterCoordinate))).hom :=
  (gaussianFixedWeierstrass_isPullback p r).isoIsPullback_hom_snd _ _ (originalGaussianFibre_isPullback p r)

#print axioms gaussianFixedWeierstrass_isPullback_on_finite_chart
#print axioms gaussianFixedWeierstrassFibreIso

end
end MumfordUpstream.GaussianWeierstrassScheme
