import MumfordUpstream.ReciprocalPencilDivisor
import MumfordUpstream.PolynomialFlatFibreStalk

/-! The multiplicity of an integral scheme-theoretic fibre of an
affine-line map in the principal divisor of its parameter. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory TopologicalSpace
open MumfordUpstream.PolynomialFibrePrincipalOpen
open MumfordUpstream.PolynomialFlatFibreStalk
open OAI.AlgebraicGeometry.Divisors.LineBundles.RationalDivisorRestriction.BundleCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.RegularDivisor.BundleCycles
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

/-- An integral fibre over a point of the affine line has coefficient
one at its generic point in the divisor of the pulled-back parameter. -/
theorem integralPrincipalFibre_genericMultiplicity {Z T : Scheme}
    [IsIntegral Z] [IsIntegral T] [IsNoetherian Z]
    {f : Z ⟶ Spec (.of ℂ[X])} {i : T ⟶ Z} {b : T ⟶ Spec (.of ℂ)} {c : ℂ}
    (h : IsPullback i b f (evalPoint c)) (ha : f.appTop (equation c) ≠ 0) :
    rationalPrincipalPointDivisor Z (globalFunctionFieldElement Z (f.appTop (equation c)))
      (i (genericPoint T)) = 1 := by
  let y := genericPoint T
  let : IsClosedImmersion (evalPoint c) := evalPoint_isClosedImmersion c
  let : IsClosedImmersion i := MorphismProperty.of_isPullback h.flip inferInstance
  let : Field (T.presheaf.stalk y) := inferInstanceAs (Field T.functionField)
  have hKer := IsLocalRing.ker_eq_maximalIdeal (i.stalkMap y).hom (i.stalkMap_surjective y)
  rw [fibre_stalk_kernel h y, germ_eq_global] at hKer
  exact regularPrincipalPointDivisor_coeff_one_of_maximalIdeal Z (f.appTop (equation c))
    ha (i y) hKer

#print axioms integralPrincipalFibre_genericMultiplicity

end
end Mumford.Betti
