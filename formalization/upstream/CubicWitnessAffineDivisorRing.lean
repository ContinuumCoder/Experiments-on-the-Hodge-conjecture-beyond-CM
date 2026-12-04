import MumfordUpstream.CubicWitnessFiniteAmbientPoints

/-! In the original Newton coordinates, the affine cubic is the
ordinary quotient by its explicitly dehomogenized polynomial. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open CubicCompactAffineChart
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicDivisorTransition
open MvPolynomial
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

abbrev witnessFiniteDivisorIdeal (A : CubicCoefficients ℂ) : Ideal NewtonAmbientRing :=
  Ideal.span {witnessFiniteAffineEquation A}

private def quotientCoordinates (A : CubicCoefficients ℂ) :
    (NewtonAmbientRing ⧸ witnessFiniteDivisorIdeal A) ≃ₐ[ℂ] CompactAffineRingAt A false :=
  Ideal.quotientEquivAlg _ _ witnessAffinePolynomialEquiv (by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {compactAffineEquationAt A false} = Ideal.span {(witnessAffinePolynomialEquiv
      (witnessAffinePolynomialEquiv.symm (compactAffineEquationAt A false)))}
    rw [AlgEquiv.apply_symm_apply])

def witnessFiniteDivisorRingIso (A : CubicCoefficients ℂ) :
    (affineSchemeOver ℂ (CompactAffineRingAt A false)).left ≅
      Spec (.of (NewtonAmbientRing ⧸ witnessFiniteDivisorIdeal A)) :=
  Scheme.Spec.mapIso (quotientCoordinates A).toRingEquiv.toCommRingCatIso.op

theorem witnessFiniteDivisorRingIso_inclusion (A : CubicCoefficients ℂ) :
    (witnessFiniteDivisorRingIso A).hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (witnessFiniteDivisorIdeal A))) =
      (witnessFiniteAffineDivisorInclusion A).left := by
  have hG : witnessFiniteAmbientAffineIso.inv.left =
      Spec.map witnessAffinePolynomialEquiv.toRingEquiv.toCommRingCatIso.hom := rfl
  have hF : (compactCubicAffineToAmbient A false).left =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {compactAffineEquationAt A false}))) := rfl
  have hQ : (witnessFiniteDivisorRingIso A).hom =
      Spec.map (quotientCoordinates A).toRingEquiv.toCommRingCatIso.hom := rfl
  rw [hQ, witnessFiniteAffineDivisorInclusion, Over.comp_left, hF, hG]
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  rfl

#print axioms witnessFiniteDivisorRingIso_inclusion

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient
