import MumfordUpstream.CyclicPeriodReciprocalScheme

/-! The first three Gaussian factors are units at their reciprocal origins. -/

namespace MumfordUpstream.GaussianReciprocalCurveFactor

open Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option linter.style.haveILetI false

variable (p : IncidenceIndex → ℂ)

private abbrev A := ReciprocalOpenRing .gaussian p
private abbrev R := ReciprocalBaseRing .gaussian p
private abbrev q := reciprocalOpenEquation .gaussian p
private abbrev K := RatFunc ℂ

def firstReciprocalBlock : ℂ[X] := ∏ i : Fin 4, (1 - C (p (.inl i)) * X)

private theorem firstReciprocalBlock_isUnit :
    IsUnit (algebraMap ℂ[X] (R p) (firstReciprocalBlock p)) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := R p) (coverReciprocalPolynomial .gaussian p)
  have he : coverReciprocalPolynomial .gaussian p = firstReciprocalBlock p *
      ∏ i : Fin 4, (1 - C (p (.inr i)) * X) := by
    simp [coverReciprocalPolynomial, firstReciprocalBlock, CoverType.firstExponent]
  have he' := (congrArg (algebraMap ℂ[X] (R p)) he).trans (map_mul (algebraMap ℂ[X] (R p)) _ _)
  exact isUnit_of_mul_isUnit_left (he' ▸ h)

private def reciprocalBlockUnit : (A p)ˣ :=
  Units.map (algebraMap (R p) (A p)).toMonoidHom (firstReciprocalBlock_isUnit p).unit

private theorem reciprocalRoot_isUnit : IsUnit (AdjoinRoot.root (q p)) := by
  apply (isUnit_pow_iff (by decide : (4 : ℕ) ≠ 0)).mp
  have h : AdjoinRoot.mk (q p) (X ^ 4 - C (algebraMap ℂ[X] (R p) (coverReciprocalPolynomial .gaussian p))) = 0 :=
    AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  rw [sub_eq_zero.mp h]
  exact (IsLocalization.Away.algebraMap_isUnit (S := R p) _).map (algebraMap (R p) (A p))

/-- The separated Gaussian curve factor is a unit everywhere on the
native reciprocal unbranched open, which contains the fibre at infinity. -/
def reciprocalCurveFactor : (A p)ˣ := (reciprocalRoot_isUnit p).unit ^ 2 * (reciprocalBlockUnit p)⁻¹

variable [Fact (Irreducible (coverPolynomial .gaussian p))]

private theorem genericFieldMap_root :
    reciprocalOpenGenericFieldMap .gaussian p (AdjoinRoot.root (q p)) = reciprocalCoveringCoordinate .gaussian p := by
  change reciprocalOpenFieldEquiv .gaussian p
    (Mumford.MonicUnitDerivativeNormalization.toFractionAdjoinRoot (K := K) (q p) (AdjoinRoot.mk (q p) X)) = _
  rw [Mumford.MonicUnitDerivativeNormalization.toFractionAdjoinRoot_mk, map_X, AdjoinRoot.mk_X,
    reciprocalOpenFieldEquiv_root]

omit [Fact (Irreducible (coverPolynomial .gaussian p))] in
private theorem reciprocalBlock_ratio :
    aeval ((RatFunc.X : K)⁻¹) (firstReciprocalBlock p) =
      algebraMap ℂ[X] K (firstBranchPolynomial p) / (RatFunc.X : K) ^ 4 := by
  unfold firstReciprocalBlock firstBranchPolynomial
  rw [map_prod, map_prod]
  simp only [map_sub, map_mul, aeval_C, aeval_X, map_one, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [← show (∏ _ : Fin 4, (RatFunc.X : K)) = RatFunc.X ^ 4 by simp, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  field_simp [RatFunc.X_ne_zero]
  rfl

private theorem genericFieldMap_block :
    reciprocalOpenGenericFieldMap .gaussian p (reciprocalBlockUnit p : A p) =
      algebraMap K (CurveField .gaussian p)
        (algebraMap ℂ[X] K (firstBranchPolynomial p) / (RatFunc.X : K) ^ 4) := by
  let g := reciprocalOpenGenericFieldMap .gaussian p
  have h0 : (reciprocalBlockUnit p : A p) = algebraMap (R p) (A p) (algebraMap ℂ[X] (R p) (firstReciprocalBlock p)) := by
    change algebraMap (R p) (A p) ((firstReciprocalBlock_isUnit p).unit : R p) = _
    rw [(firstReciprocalBlock_isUnit p).unit_spec]
  rw [h0]
  letI := reciprocalOpenFieldAlgebra .gaussian p
  have hbase (a : R p) : g (algebraMap (R p) (A p) a) = algebraMap (R p) (CurveField .gaussian p) a := by
    exact congrArg Subtype.val ((reciprocalOpenIntegralClosureEquiv .gaussian p).commutes a)
  rw [hbase, reciprocalOpenFieldAlgebra_map, ← IsScalarTower.algebraMap_apply ℂ[X] (R p) K, ← reciprocalBlock_ratio]
  congr 1
  have h : reciprocalRatFunc.toRingHom.comp (algebraMap ℂ[X] K) = (aeval ((RatFunc.X : K)⁻¹)).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, RatFunc.algebraMap_C]
      change reciprocalRatFunc (RatFunc.C c) = aeval ((RatFunc.X : K)⁻¹) (C c)
      rw [aeval_C]
      exact reciprocalRatFunc.commutes c
    · rw [RingHom.comp_apply, RatFunc.algebraMap_X]
      change reciprocalRatFunc (RatFunc.X : K) = aeval ((RatFunc.X : K)⁻¹) X
      rw [reciprocalRatFunc_X, aeval_X]
  exact RingHom.congr_fun h (firstReciprocalBlock p)

/-- The unit on the reciprocal chart has the identical function-field value
as the original first-block expression `w²/P₄` for this curve factor. -/
theorem reciprocalCurveFactor_value :
    reciprocalOpenGenericFieldMap .gaussian p (reciprocalCurveFactor p : A p) =
      coveringCoordinate .gaussian p ^ 2 /
        algebraMap K (CurveField .gaussian p) (algebraMap ℂ[X] K (firstBranchPolynomial p)) := by
  let g := reciprocalOpenGenericFieldMap .gaussian p
  let t := algebraMap K (CurveField .gaussian p) RatFunc.X
  let P := algebraMap K (CurveField .gaussian p) (algebraMap ℂ[X] K (firstBranchPolynomial p))
  have ht : t ≠ 0 := (map_ne_zero_iff _ (algebraMap K (CurveField .gaussian p)).injective).mpr RatFunc.X_ne_zero
  have hP : P ≠ 0 := (map_ne_zero_iff _ (algebraMap K (CurveField .gaussian p)).injective).mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] K)).mpr
      (Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero (p (.inl i)))))
  have hR : g ((reciprocalRoot_isUnit p).unit : A p) = reciprocalCoveringCoordinate .gaussian p := by
    rw [(reciprocalRoot_isUnit p).unit_spec]
    exact genericFieldMap_root p
  have hI : g (↑(reciprocalBlockUnit p)⁻¹ : A p) = (g (reciprocalBlockUnit p : A p))⁻¹ := by
    change ((Units.map g.toMonoidHom (reciprocalBlockUnit p)⁻¹ : (CurveField .gaussian p)ˣ) : CurveField .gaussian p) = _
    rw [map_inv, Units.val_inv_eq_inv_val]
    rfl
  unfold reciprocalCurveFactor
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
  change g ((reciprocalRoot_isUnit p).unit : A p) ^ 2 * g (↑(reciprocalBlockUnit p)⁻¹ : A p) =
    coveringCoordinate .gaussian p ^ 2 / P
  rw [hR, hI, show g (reciprocalBlockUnit p : A p) = _ from genericFieldMap_block p]
  simp only [map_div₀, map_pow, reciprocalCoveringCoordinate]
  change (coveringCoordinate .gaussian p / t ^ 2) ^ 2 * (P / t ^ 4)⁻¹ = coveringCoordinate .gaussian p ^ 2 / P
  field_simp [ht, hP]

#print axioms reciprocalCurveFactor_value

end

end MumfordUpstream.GaussianReciprocalCurveFactor
