import MumfordUpstream.GaussianEllipticPointRotation
import MumfordUpstream.GaussianCompactOrderedChart

/-! Comparing the compact elliptic actions to the compensating
rotations in the ordered Gaussian quotient. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open CategoryTheory
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open MumfordUpstream.CyclicPeriodCompactCurve

noncomputable section

private theorem gaussian_inverse_i_pow (n : ℕ) : ((-Complex.I)^n)⁻¹ = Complex.I^n := by
  rw [← inv_pow, inv_neg, Complex.inv_I, neg_neg]

private theorem gaussian_compensating_pow (n : ℕ) : (-Complex.I)^(3*n) = Complex.I^n := by
  rw [pow_mul]
  congr 1
  rw [show (3 : ℕ) = 2+1 by decide, pow_succ, neg_sq, Complex.I_sq]
  ring

private theorem sign_compensating_pow (n : ℕ) : (-1 : ℂ)^(3*n) = (-1)^n := by
  rw [pow_mul]
  congr 1
  norm_num

/-- The ordinary elliptic factor contributes the inverse product of the
four chosen covering characters, expressed in its original coordinates. -/
theorem ellipticMatchingRotation_finitePoint
    (t : compactCurve .E₀ ≅ compactCurve .E₀)
    (ht : t.hom ≫ compactStructureMap .E₀ = compactStructureMap .E₀)
    (hChart : (ellipticChartInclusion false).left ≫ t.hom =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom ellipticAffineRotation.toRingHom) ≫
        (ellipticChartInclusion false).left)
    (z : FinitePoint .E₀) (n : ℕ) :
    let d : End (compactOver .E₀) := End.of (Over.homMk t.hom ht)
    ∃ w : FinitePoint .E₀, w.val = ((-1)^n*z.val.1,Complex.I^n*z.val.2) ∧
      schemeComplexPoints.map ((d^(3*n)).asHom) (finitePointInclusion .E₀ z) =
        finitePointInclusion .E₀ w := by
  simpa only [gaussian_compensating_pow, sign_compensating_pow] using
    ellipticRotation_power_finitePoint t ht hChart z (3*n)

/-- On the quartic elliptic factor the original root is reciprocal
to the normalized chart root. It therefore has the positive rotation. -/
theorem quarticMatchingRotation_finitePoint
    (t : compactCurve .E_g ≅ compactCurve .E_g)
    (ht : t.hom ≫ compactStructureMap .E_g = compactStructureMap .E_g)
    (hGeneric : compactAuxiliaryGenericPoint .E_g ≫ t.hom =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom gaussianAuxiliaryQuarticDeck.toRingHom) ≫
        compactAuxiliaryGenericPoint .E_g)
    (z : FiniteUnmarkedPoint .E_g) (n : ℕ) :
    let d : End (compactOver .E_g) := End.of (Over.homMk t.hom ht)
    ∃ w : FiniteUnmarkedPoint .E_g,
      (finiteGaussianOriginalCoordinates w).val =
        ((finiteGaussianOriginalCoordinates z).val.1,Complex.I^n*(finiteGaussianOriginalCoordinates z).val.2) ∧
      schemeComplexPoints.map ((d^n).asHom) (finitePointInclusion .E_g z.val) =
        finitePointInclusion .E_g w.val := by
  obtain ⟨w,hc,hm⟩ := quarticRotation_power_finitePoint t ht hGeneric z.val n
  have hpar := congrArg (fun a : ℂ × ℂ => a.1) hc
  have hroot := congrArg (fun a : ℂ × ℂ => a.2) hc
  change w.val.1 = z.val.val.1 at hpar
  change w.val.2 = (-Complex.I)^n*z.val.val.2 at hroot
  have hw : finiteParameterPoint w.val.1 ∉ markedParameters .E_g := hpar.symm ▸ z.property
  refine ⟨⟨w,hw⟩,?_,hm⟩
  change (w.val.1, w.val.1*(w.val.1-1)/w.val.2) =
    (z.val.val.1, Complex.I^n*(z.val.val.1*(z.val.val.1-1)/z.val.val.2))
  refine Prod.ext hpar ?_
  change w.val.1*(w.val.1-1)/w.val.2 =
    Complex.I^n*(z.val.val.1*(z.val.val.1-1)/z.val.val.2)
  rw [hpar, hroot, div_eq_mul_inv, mul_inv_rev, gaussian_inverse_i_pow, div_eq_mul_inv]
  ring

#print axioms ellipticMatchingRotation_finitePoint
#print axioms quarticMatchingRotation_finitePoint

end
end MumfordUpstream.GaussianAuxiliaryCurves
