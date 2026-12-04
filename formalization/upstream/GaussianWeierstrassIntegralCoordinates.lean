import MumfordUpstream.GaussianWeierstrassScheme

/-! Integrality of the ordered Gaussian coordinates over the actual
branch-free Weierstrass coordinate ring. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open Polynomial Mumford.Cubic
open MumfordUpstream.GaussianAuxiliaryCurves
open scoped BigOperators

noncomputable section

set_option backward.defeqAttrib.useBackward false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 5000

private abbrev A := OrderedAffineRing
private abbrev B := WeierstrassOpenRing

variable (p : IncidenceIndex → ℂ)

/-- The relative algebra structure is induced by the actual Weierstrass map. -/
abbrev orderedWeierstrassAlgebra : Algebra (B p) (A p) := (weierstrassOpenMapAlgHom p).toRingHom.toAlgebra

attribute [local instance] orderedWeierstrassAlgebra

instance orderedWeierstrass_isScalarTower : IsScalarTower ℂ (B p) (A p) :=
  IsScalarTower.of_algebraMap_eq fun z => ((weierstrassOpenMapAlgHom p).commutes z).symm

private theorem coordinate_isIntegral (i : Fin 5) :
    IsIntegral (B p) (weierstrassOpenMapAlgHom p (openBase p (MvPolynomial.X i))) := by
  change IsIntegral (B p) (algebraMap (B p) (A p) _)
  exact isIntegral_algebraMap

private theorem integral_targetUnit (u : (B p)ˣ) :
    IsIntegral (B p) (↑(Units.map (weierstrassOpenMapAlgHom p).toMonoidHom u) : A p) := by
  change IsIntegral (B p) (algebraMap (B p) (A p) (u : B p))
  exact isIntegral_algebraMap

private def cubicCoefficient (i : Fin 5) : B p := openBase p (MvPolynomial.X i)

theorem orderedParameter_isIntegral (i : Fin 3) : IsIntegral (B p) (sourceT p i) := by
  let q : (B p)[X] := X ^ 3 -
    (C (cubicCoefficient p 0) * X ^ 2 - C (cubicCoefficient p 1) * X + C (cubicCoefficient p 2))
  have hm : q.Monic := monic_X_pow_sub (by compute_degree!)
  have h₀ := congrFun (weierstrassOpenMap_baseCoordinates p) (0 : Fin 5)
  have h₁ := congrFun (weierstrassOpenMap_baseCoordinates p) (1 : Fin 5)
  have h₂ := congrFun (weierstrassOpenMap_baseCoordinates p) (2 : Fin 5)
  have h₀' : algebraMap (B p) (A p) (cubicCoefficient p 0) = sourceT p 0 + sourceT p 1 + sourceT p 2 := h₀
  have h₁' : algebraMap (B p) (A p) (cubicCoefficient p 1) =
      sourceT p 0 * sourceT p 1 + sourceT p 0 * sourceT p 2 + sourceT p 1 * sourceT p 2 := h₁
  have h₂' : algebraMap (B p) (A p) (cubicCoefficient p 2) = sourceT p 0 * sourceT p 1 * sourceT p 2 := h₂
  refine ⟨q, hm, ?_⟩
  change aeval (sourceT p i) q = 0
  simp only [q, map_sub, map_pow, map_mul, map_add, aeval_X, aeval_C, h₀', h₁', h₂']
  have hprod (z : A p) :
      z ^ 3 - ((sourceT p 0 + sourceT p 1 + sourceT p 2) * z ^ 2 -
          (sourceT p 0 * sourceT p 1 + sourceT p 0 * sourceT p 2 + sourceT p 1 * sourceT p 2) * z +
            sourceT p 0 * sourceT p 1 * sourceT p 2) = ∏ j, (z - sourceT p j) := by
    rw [Fin.prod_univ_three]
    ring
  rw [hprod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

theorem auxiliaryParameter_isIntegral : IsIntegral (B p) (sourceS p) := by
  have h := coordinate_isIntegral p 3
  have h₃ := congrFun (weierstrassOpenMap_baseCoordinates p) (3 : Fin 5)
  change weierstrassOpenMapAlgHom p (openBase p (MvPolynomial.X 3)) = sourceS p at h₃
  rwa [h₃] at h

theorem orderedCurveRoot_isIntegral (i : Fin 3) : IsIntegral (B p) (sourceCurveRoot p i : A p) := by
  apply IsIntegral.of_pow (n := 4) (by decide)
  rw [sourceCurveRoot_pow]
  apply IsIntegral.prod _
  intro j _
  apply (orderedParameter_isIntegral p i).sub
  rw [IsScalarTower.algebraMap_apply ℂ (B p) (A p)]
  exact isIntegral_algebraMap

theorem gaussianOriginalRoot_isIntegral : IsIntegral (B p) (sourceOriginalRoot p : A p) := by
  apply IsIntegral.of_pow (n := 4) (by decide)
  rw [sourceOriginalRoot_pow]
  have hs := auxiliaryParameter_isIntegral p
  exact (hs.pow _).mul ((hs.sub isIntegral_one).pow _)

private def orderedRoot (i : Fin 4) : (A p)ˣ :=
  Fin.lastCases (sourceOriginalRoot p) (sourceCurveRoot p) i

private theorem orderedRoot_isIntegral (i : Fin 4) : IsIntegral (B p) (orderedRoot p i : A p) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [orderedRoot, Fin.lastCases_last] using gaussianOriginalRoot_isIntegral p
  · simpa only [orderedRoot, Fin.lastCases_castSucc] using orderedCurveRoot_isIntegral p j

theorem rootProduct_inv_isIntegral : IsIntegral (B p) (↑((rootProductUnit p)⁻¹) : A p) := by
  apply IsIntegral.of_pow (n := 4) (by decide)
  have h := congrArg (fun u : (A p)ˣ => u⁻¹) (weierstrassCoefficientUnit_pullback p)
  rw [← map_inv, ← inv_pow] at h
  rw [← Units.val_pow_eq_pow_val, ← h]
  exact integral_targetUnit p _

private theorem orderedRoot_inv_isIntegral (i : Fin 4) :
    IsIntegral (B p) (↑((orderedRoot p i)⁻¹) : A p) := by
  let v := ∏ j ∈ Finset.univ.erase i, orderedRoot p j
  have hv : v * orderedRoot p i = rootProductUnit p := by
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i), Fin.prod_univ_castSucc]
    simp only [orderedRoot, Fin.lastCases_last, Fin.lastCases_castSucc, rootProductUnit]
  have he : (orderedRoot p i)⁻¹ = v * (rootProductUnit p)⁻¹ := by
    rw [← hv, mul_inv_rev, mul_left_comm, mul_inv_cancel, mul_one]
  rw [he, Units.val_mul]
  apply IsIntegral.mul _ (rootProduct_inv_isIntegral p)
  rw [Units.coe_prod]
  exact IsIntegral.prod _ fun j _ => orderedRoot_isIntegral p j

theorem orderedCurveRoot_inv_isIntegral (i : Fin 3) :
    IsIntegral (B p) (↑((sourceCurveRoot p i)⁻¹) : A p) := by
  simpa only [orderedRoot, Fin.lastCases_castSucc] using orderedRoot_inv_isIntegral p i.castSucc

theorem gaussianOriginalRoot_inv_isIntegral :
    IsIntegral (B p) (↑((sourceOriginalRoot p)⁻¹) : A p) := by
  simpa only [orderedRoot, Fin.lastCases_last] using orderedRoot_inv_isIntegral p (Fin.last 3)

theorem gaussianNormalizedRoot_isIntegral : IsIntegral (B p) (normalizedRoot p) := by
  have hw := sourceOriginalRoot_mul_normalized p
  have he : normalizedRootUnit p = (sourceOriginalRoot p)⁻¹ * sourceSProductUnit p := by
    rw [← hw, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [← normalizedRootUnit_val, he, Units.val_mul, ← weierstrassAuxiliaryUnit_pullback]
  exact (gaussianOriginalRoot_inv_isIntegral p).mul (integral_targetUnit p _)

theorem auxiliaryDenominator_inv_isIntegral :
    IsIntegral (B p) (↑((sourceSProductUnit p)⁻¹) : A p) := by
  rw [← weierstrassAuxiliaryUnit_pullback, ← map_inv]
  exact integral_targetUnit p _

private def sourceEllipticXUnit : (A p)ˣ :=
  Units.map (ellipticAffineInclusion p).toMonoidHom ellipticParameterFactor

private theorem sourceEllipticXUnit_val : (sourceEllipticXUnit p : A p) = sourceEllipticX p := by
  rw [sourceEllipticXUnit, Units.coe_map, ellipticParameterFactor_val]
  rfl

theorem ellipticParameter_isIntegral : IsIntegral (B p) (sourceEllipticX p) := by
  have he : sourceEllipticXUnit p = (rootProductUnit p)⁻¹ ^ 2 * sourceXUnit p := by
    rw [sourceXUnit, ← mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, one_mul]
    rfl
  rw [← sourceEllipticXUnit_val, he, Units.val_mul, Units.val_pow_eq_pow_val, ← weierstrassXUnit_pullback]
  exact ((rootProduct_inv_isIntegral p).pow _).mul (integral_targetUnit p _)

theorem ellipticParameter_inv_isIntegral :
    IsIntegral (B p) (↑((sourceEllipticXUnit p)⁻¹) : A p) := by
  have he : (sourceEllipticXUnit p)⁻¹ = rootProductUnit p ^ 2 * (sourceXUnit p)⁻¹ := by
    rw [sourceXUnit, mul_inv_rev, mul_left_comm, mul_inv_cancel, mul_one]
    rfl
  rw [he, Units.val_mul, Units.val_pow_eq_pow_val, ← weierstrassXUnit_pullback, ← map_inv]
  have hr : IsIntegral (B p) (rootProductUnit p : A p) := by
    rw [rootProductUnit, Units.val_mul, Units.coe_prod]
    exact (IsIntegral.prod _ fun i _ => orderedCurveRoot_isIntegral p i).mul (gaussianOriginalRoot_isIntegral p)
  exact (hr.pow _).mul (integral_targetUnit p _)

theorem ellipticRoot_isIntegral : IsIntegral (B p) (sourceEllipticY p) := by
  have he : sourceEllipticY p =
      (↑((rootProductUnit p)⁻¹) : A p) ^ 3 * sourceY p := by
    rw [sourceY, ← mul_assoc, ← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow, one_mul]
  rw [he, ← weierstrassOpenMap_root]
  change IsIntegral (B p) (_ * algebraMap (B p) (A p) (openRoot p))
  exact ((rootProduct_inv_isIntegral p).pow _).mul isIntegral_algebraMap

#print axioms orderedParameter_isIntegral
#print axioms ellipticRoot_isIntegral

end

end MumfordUpstream.GaussianWeierstrassScheme
