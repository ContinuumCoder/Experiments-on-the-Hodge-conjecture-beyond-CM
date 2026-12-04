import MumfordUpstream.GaussianNativeCurveProduct
import MumfordUpstream.GaussianAffineFactorCoordinates

/-! The ordinary component points of the native compact product are
the compact points of the five affine tensor characters. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open CategoryTheory CategoryTheory.Limits
open Mumford.Betti Mumford.Cubic Mumford.QuaternionHodgeStructure
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

private abbrev factors (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :=
  auxiliaryCurveFactors (compactPeriodVariety .gaussian p hp) gaussianEllipticFactor

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

def gaussianCompactCharacterFactorPoint (χ : affineComplexPoints (OrderedAffineRing p)) :
    ∀ i : Fin 5, schemeComplexPoints ((factors p hp i).toOver) :=
  let c (j : Fin 3) := affineSchemePointEquiv _ (χ.comp (orderedCurveAffineInclusion p j)) ≫
    compactPeriodUnbranchedOpenOver .gaussian p hp
  let e₀ := affineSchemePointEquiv _ (χ.comp (ellipticAffineInclusion p)) ≫ auxiliaryUnmarkedChartOver .E₀
  let e₁ := affineSchemePointEquiv _ (χ.comp (gaussianAffineInclusion p)) ≫ auxiliaryUnmarkedChartOver .E_g
  Fin.cases (c 0) (Fin.cases (c 1) (Fin.cases (c 2) (Fin.cases e₀ (Fin.cases e₁ fun i => Fin.elim0 i))))

/-- The chart projection takes the character of the corresponding
factor of the same tensor algebra used in the actual graph. -/
@[reassoc] theorem gaussianNativeAffineOpen_character_projection (χ : affineComplexPoints (OrderedAffineRing p))
    (i : Fin 5) :
    affineSchemePointEquiv _ χ ≫ gaussianNativeAffineOpen p hp ≫ curveFactorProjection (factors p hp) i =
      gaussianCompactCharacterFactorPoint p hp χ i := by
  have h : (gaussianNativeProductIso p hp).inv ≫ curveFactorProjection (factors p hp) i =
      gaussianCompactProjection p hp i := by
    rw [← gaussianNativeProductIso_projection, Iso.inv_hom_id_assoc]
  unfold gaussianNativeAffineOpen
  rw [Category.assoc, h, ← Category.assoc]
  change schemeComplexPoints.map (gaussianOrderedAffineChartOpen p hp) (affineSchemePointEquiv _ χ) ≫ _ = _
  rw [gaussianOrderedAffineChartOpen_character]
  change curveOrderedProductLift (factors p hp) (gaussianCompactCharacterFactorPoint p hp χ) ≫
    gaussianCompactProjection p hp i = _
  unfold gaussianCompactProjection
  rw [eqToHom_refl, Category.id_comp]
  exact curveOrderedProductLift_projection (factors p hp) (gaussianCompactCharacterFactorPoint p hp χ) i

#print axioms gaussianNativeAffineOpen_character_projection

end
end MumfordUpstream.GaussianAuxiliaryCurves
