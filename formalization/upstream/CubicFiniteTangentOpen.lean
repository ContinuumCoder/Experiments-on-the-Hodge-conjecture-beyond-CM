import MumfordUpstream.CubicFiniteAffineEvaluation
import Mumford.CubicTangentPolynomialSpecialization

/-! A single regular function cuts out a finite cubic chart open covered
by the tangent parametrization. -/

namespace MumfordUpstream.CubicCompactAffineChart

open CategoryTheory Mumford.CubicDivisorTransition

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable (A : CubicCoefficients ℂ)

private abbrev R := CompactAffineRingAt A false

def finiteTangentOpenEquation : R A :=
  let a := algebraMap ℂ (R A) A.a6.f⁻¹
  let v := finiteCubicCoordinate A
  let C := A.map (algebraMap ℂ (R A))
  v 1 * v 4 * (tangentIncidencePolynomialOver C a (v 0) (v 1) (v 2) (v 3)).coeff 2 *
    tangentResultantOver C a (v 0) (v 1) (v 2) (v 3) (v 4)

theorem finiteTangentOpenEquation_character (χ : R A →ₐ[ℂ] ℂ) :
    let v := fun i => χ (finiteCubicCoordinate A i)
    χ (finiteTangentOpenEquation A) = v 1 * v 4 * (tangentIncidencePolynomial A (v 0) (v 1) (v 2) (v 3)).coeff 2 *
      (tangentIncidencePolynomial A (v 0) (v 1) (v 2) (v 3)).resultant
        (tangentBPolynomial A (v 0) * tangentLeadingPolynomial A (v 0) (v 1) (v 2) (v 3) (v 4)) 2 5 := by
  let a := algebraMap ℂ (R A) A.a6.f⁻¹
  let u := finiteCubicCoordinate A
  let v := fun i => χ (u i)
  let C := A.map (algebraMap ℂ (R A))
  have hC : C.map χ = A := by
    have hL (L : LinearCoefficients ℂ) : (L.map (algebraMap ℂ (R A))).map χ = L := by
      cases L
      simp only [LinearCoefficients.map,χ.commutes,Algebra.algebraMap_self_apply]
    cases A
    simp only [C,CubicCoefficients.map,hL,χ.commutes,Algebra.algebraMap_self_apply]
  have ha : χ a = A.a6.f⁻¹ := (χ.commutes _).trans (Algebra.algebraMap_self_apply _)
  have hcoeff : χ ((tangentIncidencePolynomialOver C a (u 0) (u 1) (u 2) (u 3)).coeff 2) =
      (tangentIncidencePolynomial A (v 0) (v 1) (v 2) (v 3)).coeff 2 := by
    change χ.toRingHom ((tangentIncidencePolynomialOver C a (u 0) (u 1) (u 2) (u 3)).coeff 2) = _
    rw [← Polynomial.coeff_map,map_tangentIncidencePolynomialOver χ.toRingHom C a (u 0) (u 1) (u 2) (u 3)]
    change (tangentIncidencePolynomialOver (C.map χ) (χ a) (v 0) (v 1) (v 2) (v 3)).coeff 2 = _
    rw [hC,ha,tangentIncidencePolynomialOver_eq]
  have hR : χ (tangentResultantOver C a (u 0) (u 1) (u 2) (u 3) (u 4)) =
      (tangentIncidencePolynomial A (v 0) (v 1) (v 2) (v 3)).resultant
        (tangentBPolynomial A (v 0) * tangentLeadingPolynomial A (v 0) (v 1) (v 2) (v 3) (v 4)) 2 5 := by
    change χ.toRingHom (tangentResultantOver C a (u 0) (u 1) (u 2) (u 3) (u 4)) = _
    rw [map_tangentResultantOver χ.toRingHom C a (u 0) (u 1) (u 2) (u 3) (u 4)]
    change tangentResultantOver (C.map χ) (χ a) (v 0) (v 1) (v 2) (v 3) (v 4) = _
    rw [hC,ha,tangentResultantOver_eq]
  change χ (u 1 * u 4 * (tangentIncidencePolynomialOver C a (u 0) (u 1) (u 2) (u 3)).coeff 2 *
    tangentResultantOver C a (u 0) (u 1) (u 2) (u 3) (u 4)) = _
  rw [map_mul,map_mul,map_mul,hcoeff,hR]

theorem finiteAffineTangentEvaluation_hits_open (ha : A.a6.f ≠ 0)
    (χ : R A →ₐ[ℂ] ℂ) (hχ : χ (finiteTangentOpenEquation A) ≠ 0) :
    ∃ ψ : TangentParameterRing A →ₐ[ℂ] ℂ, ψ.comp (finiteAffineTangentEvaluation A ha) = χ := by
  rw [finiteTangentOpenEquation_character] at hχ
  have h := left_ne_zero_of_mul hχ
  have h' := left_ne_zero_of_mul h
  apply finiteAffineTangentEvaluation_hits A ha χ (left_ne_zero_of_mul h') (right_ne_zero_of_mul h')
    (right_ne_zero_of_mul h) (right_ne_zero_of_mul hχ)

#print axioms finiteAffineTangentEvaluation_hits_open

end
end MumfordUpstream.CubicCompactAffineChart
