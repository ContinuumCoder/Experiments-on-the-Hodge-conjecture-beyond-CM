import MumfordUpstream.GaussianOrderedAffineScheme
import MumfordUpstream.GaussianCompactGraph
import MumfordUpstream.GaussianEllipticCompanionMaps
import MumfordUpstream.NormalizedCurveWordEvaluation
import MumfordUpstream.CurveProductLift

/-! Identifying the categorical product in the Gaussian quotient
with the projective product used for the Betti words. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Mumford.Betti Mumford.Cubic Mumford.QuaternionHodgeStructure
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev factors (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :=
  auxiliaryCurveFactors (compactPeriodVariety .gaussian p hp) gaussianEllipticFactor

private theorem gaussianScheme_eq (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    curveOrderedProductScheme (factors p hp) = gaussianCompactProductScheme p hp := rfl

/-- The compact ordered product used in the quotient is the same
scheme product as the one used for the normalized exterior words. -/
def gaussianNativeProductIso (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    (productOfCurves (factors p hp)).toOver ≅ gaussianCompactProductScheme p hp :=
  curveOrderedProductPresentation (factors p hp) ≪≫ eqToIso (gaussianScheme_eq p hp)

def gaussianCompactProjection (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (i : Fin 5) :
    gaussianCompactProductScheme p hp ⟶ (factors p hp i).toOver :=
  eqToHom (gaussianScheme_eq p hp).symm ≫ curveOrderedProductProjection (factors p hp) i

@[reassoc] theorem gaussianNativeProductIso_projection (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (i : Fin 5) :
    (gaussianNativeProductIso p hp).hom ≫ gaussianCompactProjection p hp i =
      curveFactorProjection (factors p hp) i := by
  simp only [gaussianNativeProductIso, gaussianCompactProjection, Iso.trans_hom, eqToIso.hom,
    Category.assoc, eqToHom_refl, Category.id_comp,
    curveOrderedProductPresentation_projection]

/-- The branch-free ordered affine chart of the Gaussian construction
is an actual open in the projective variety carrying the words. -/
def gaussianNativeAffineOpen (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    affineSchemeOver ℂ (OrderedAffineRing p) ⟶ (productOfCurves (factors p hp)).toOver :=
  gaussianOrderedAffineChartOpen p hp ≫ (gaussianNativeProductIso p hp).inv

instance (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    IsOpenImmersion (gaussianNativeAffineOpen p hp).left := by
  let : IsIso (gaussianNativeProductIso p hp).inv.left :=
    ((Over.forget _).mapIso (gaussianNativeProductIso p hp)).isIso_inv
  exact inferInstanceAs (IsOpenImmersion
    ((gaussianOrderedAffineChartOpen p hp).left ≫ (gaussianNativeProductIso p hp).inv.left))

#print axioms gaussianNativeProductIso
#print axioms gaussianNativeProductIso_projection

end
end MumfordUpstream.GaussianAuxiliaryCurves
