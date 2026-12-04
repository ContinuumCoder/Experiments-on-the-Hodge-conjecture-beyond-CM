import Mumford.CyclicPeriodReciprocalField
import Mumford.MonicUnitDerivativeNormalization

/-! The étale neighbourhood of the reciprocal origin in the actual Kummer normalization. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic
open scoped RatFunc

noncomputable section

set_option maxHeartbeats 1000000

variable (b : CoverType) (p : IncidenceIndex → ℂ)

private abbrev K := RatFunc ℂ

theorem coverReciprocalPolynomial_ne_zero : coverReciprocalPolynomial b p ≠ 0 := by
  intro h
  have := coverReciprocalPolynomial_eval_zero b p
  rw [h, eval_zero] at this
  exact zero_ne_one this

/-- Invert the reciprocal branch function. This chart includes its origin. -/
abbrev ReciprocalBaseRing := Localization.Away (coverReciprocalPolynomial b p)

instance reciprocalBase_isDomain : IsDomain (ReciprocalBaseRing b p) :=
  IsLocalization.Away.isDomain _ (coverReciprocalPolynomial_ne_zero b p)

private theorem reciprocalBranchUnitInRatFunc :
    IsUnit (algebraMap ℂ[X] K (coverReciprocalPolynomial b p)) :=
  (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] K)).mpr
    (coverReciprocalPolynomial_ne_zero b p) |>.isUnit

instance reciprocalBase_ratFuncAlgebra : Algebra (ReciprocalBaseRing b p) K :=
  (IsLocalization.Away.lift (coverReciprocalPolynomial b p) (reciprocalBranchUnitInRatFunc b p)).toAlgebra

instance reciprocalBase_ratFuncTower : IsScalarTower ℂ[X] (ReciprocalBaseRing b p) K := by
  refine IsScalarTower.of_algebraMap_eq (R := ℂ[X]) (S := ReciprocalBaseRing b p) (A := K) ?_
  intro x
  exact (IsLocalization.Away.lift_eq (S := ReciprocalBaseRing b p) (coverReciprocalPolynomial b p)
    (reciprocalBranchUnitInRatFunc b p) x).symm

private instance reciprocalBase_isFractionRing : IsFractionRing (ReciprocalBaseRing b p) K :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (.powers (coverReciprocalPolynomial b p))
    (ReciprocalBaseRing b p) K

private instance reciprocalBase_isIntegrallyClosed : IsIntegrallyClosed (ReciprocalBaseRing b p) :=
  isIntegrallyClosed_of_isLocalization (ReciprocalBaseRing b p)
    (.powers (coverReciprocalPolynomial b p)) (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr (coverReciprocalPolynomial_ne_zero b p)))

def reciprocalOpenEquation : (ReciprocalBaseRing b p)[X] :=
  X ^ b.coverDegree -
    C (algebraMap ℂ[X] (ReciprocalBaseRing b p) (coverReciprocalPolynomial b p))

abbrev ReciprocalOpenRing := AdjoinRoot (reciprocalOpenEquation b p)

theorem reciprocalOpenEquation_monic : (reciprocalOpenEquation b p).Monic :=
  monic_X_pow_sub_C _ b.coverDegree_ne_zero

theorem reciprocalOpenEquation_derivative_isUnit :
    IsUnit (AdjoinRoot.mk (reciprocalOpenEquation b p) (reciprocalOpenEquation b p).derivative) := by
  let S := ReciprocalBaseRing b p
  let f := reciprocalOpenEquation b p
  let A := ReciprocalOpenRing b p
  let y := AdjoinRoot.root f
  let r := algebraMap ℂ[X] S (coverReciprocalPolynomial b p)
  have hr : IsUnit r := IsLocalization.Away.algebraMap_isUnit (S := S) _
  have hn : IsUnit (b.coverDegree : S) := by
    let u : ℂˣ := Units.mk0 _ (Nat.cast_ne_zero.mpr b.coverDegree_ne_zero)
    have h := (u.isUnit.map (algebraMap ℂ S))
    change IsUnit (algebraMap ℂ S (b.coverDegree : ℂ)) at h
    simpa only [map_natCast] using h
  have hy : y ^ b.coverDegree = algebraMap S A r := by
    have h : AdjoinRoot.mk f f = 0 := AdjoinRoot.mk_self
    change AdjoinRoot.mk f (X ^ b.coverDegree - C r) = 0 at h
    rw [map_sub, map_pow, AdjoinRoot.mk_C] at h
    exact sub_eq_zero.mp h
  have := hr.map (algebraMap S A)
  have hp : IsUnit (y ^ b.coverDegree) := hy ▸ this
  have hY := (isUnit_pow_iff b.coverDegree_ne_zero).mp hp
  have hf : AdjoinRoot.mk f (X ^ b.coverDegree - C r).derivative =
      algebraMap S A (b.coverDegree : S) * y ^ (b.coverDegree - 1) := by
    simp [derivative_X_pow, y, AdjoinRoot.mk_X]
  change IsUnit (AdjoinRoot.mk f (X ^ b.coverDegree - C r).derivative)
  rw [hf]
  exact (hn.map (algebraMap S A)).mul (hY.pow _)

theorem reciprocalOpenRing_etale : Algebra.Etale (ReciprocalBaseRing b p) (ReciprocalOpenRing b p) :=
  Mumford.MonicUnitDerivativeNormalization.etale_of_unit_derivative (reciprocalOpenEquation b p)
    (reciprocalOpenEquation_monic b p) (reciprocalOpenEquation_derivative_isUnit b p)

theorem reciprocalOpenRing_smooth : Algebra.Smooth ℂ (ReciprocalOpenRing b p) := by
  let : Algebra.Smooth ℂ ℂ[X] := {}
  let : Algebra.Etale ℂ[X] (ReciprocalBaseRing b p) :=
    Algebra.Etale.of_isLocalizationAway (coverReciprocalPolynomial b p)
  let : Algebra.Etale (ReciprocalBaseRing b p) (ReciprocalOpenRing b p) :=
    reciprocalOpenRing_etale b p
  let : Algebra.Smooth ℂ (ReciprocalBaseRing b p) :=
    Algebra.Smooth.comp ℂ ℂ[X] (ReciprocalBaseRing b p)
  exact Algebra.Smooth.comp ℂ (ReciprocalBaseRing b p) (ReciprocalOpenRing b p)

/-- The reciprocal neighbourhood has the full Kummer degree over its base. -/
def reciprocalOpenBasis :
    Module.Basis (Fin b.coverDegree) (ReciprocalBaseRing b p) (ReciprocalOpenRing b p) :=
  (AdjoinRoot.powerBasisAux' (reciprocalOpenEquation_monic b p)).reindex
    (finCongr (show (reciprocalOpenEquation b p).natDegree = b.coverDegree by apply natDegree_X_pow_sub_C))

private theorem reciprocalOpenEquation_fraction_map :
    ((reciprocalOpenEquation b p).map (algebraMap (ReciprocalBaseRing b p) K)).map
      (reciprocalRatFunc.toRingHom) = reciprocalKummerPolynomial b p := by
  unfold reciprocalOpenEquation reciprocalKummerPolynomial
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
    ← IsScalarTower.algebraMap_apply ℂ[X] (ReciprocalBaseRing b p) K,
    show reciprocalRatFunc.toRingHom (algebraMap ℂ[X] K (coverReciprocalPolynomial b p)) =
      aeval ((RatFunc.X : K)⁻¹) (coverReciprocalPolynomial b p) from reciprocalRatFunc_polynomial _]

private theorem reciprocalOpenEquation_fraction_associated :
    Associated (((reciprocalOpenEquation b p).map (algebraMap (ReciprocalBaseRing b p) K)).map
      (reciprocalRatFunc.toRingHom)) (reciprocalKummerPolynomial b p) := by
  rw [reciprocalOpenEquation_fraction_map]

/-- The rational-root algebra of the reciprocal chart, with its own parameter X. -/
abbrev ReciprocalOpenRationalField :=
  AdjoinRoot ((reciprocalOpenEquation b p).map (algebraMap (ReciprocalBaseRing b p) K))

variable [Fact (Irreducible (coverPolynomial b p))]

/-- The rational field of the reciprocal chart is the original actual field,
with the new parameter sent to the inverse of the old parameter. -/
def reciprocalOpenFieldEquiv : ReciprocalOpenRationalField b p ≃ₐ[ℂ] CurveField b p :=
  (AdjoinRoot.mapAlgEquiv reciprocalRatFunc _ _ (reciprocalOpenEquation_fraction_associated b p)).trans
    ((reciprocalCurveFieldEquiv b p).restrictScalars ℂ)

private theorem reciprocalOpenFieldEquiv_coefficient (c : K) :
    reciprocalOpenFieldEquiv b p (algebraMap K (ReciprocalOpenRationalField b p) c) =
      algebraMap K (CurveField b p) (reciprocalRatFunc c) := by
  rw [reciprocalOpenFieldEquiv, AlgEquiv.trans_apply]
  let f := (reciprocalOpenEquation b p).map (algebraMap (ReciprocalBaseRing b p) K)
  let g := reciprocalKummerPolynomial b p
  let h := reciprocalOpenEquation_fraction_associated b p
  change (reciprocalCurveFieldEquiv b p)
    (AdjoinRoot.map reciprocalRatFunc.toRingHom f g h.symm.dvd (AdjoinRoot.of f c)) = _
  rw [AdjoinRoot.map_of]
  exact (reciprocalCurveFieldEquiv b p).commutes (reciprocalRatFunc c)

theorem reciprocalOpenFieldEquiv_root :
    reciprocalOpenFieldEquiv b p (AdjoinRoot.root
      ((reciprocalOpenEquation b p).map (algebraMap (ReciprocalBaseRing b p) K))) =
      reciprocalCoveringCoordinate b p := by
  rw [reciprocalOpenFieldEquiv, AlgEquiv.trans_apply]
  let f := (reciprocalOpenEquation b p).map (algebraMap (ReciprocalBaseRing b p) K)
  let g := reciprocalKummerPolynomial b p
  let h := reciprocalOpenEquation_fraction_associated b p
  change (reciprocalCurveFieldEquiv b p)
    (AdjoinRoot.map reciprocalRatFunc.toRingHom f g h.symm.dvd (AdjoinRoot.root f)) = _
  rw [AdjoinRoot.map_root]
  exact reciprocalCurveFieldEquiv_root b p

/-- The original field regarded as an algebra over the localized reciprocal line. -/
abbrev reciprocalOpenFieldAlgebra : Algebra (ReciprocalBaseRing b p) (CurveField b p) :=
  ((reciprocalOpenFieldEquiv b p).toRingHom.comp
    (algebraMap (ReciprocalBaseRing b p) (ReciprocalOpenRationalField b p))).toAlgebra

theorem reciprocalOpenFieldAlgebra_map (x : ReciprocalBaseRing b p) :
    letI := reciprocalOpenFieldAlgebra b p
    algebraMap (ReciprocalBaseRing b p) (CurveField b p) x =
      algebraMap K (CurveField b p) (reciprocalRatFunc (algebraMap (ReciprocalBaseRing b p) K x)) := by
  change reciprocalOpenFieldEquiv b p (algebraMap (ReciprocalBaseRing b p) (ReciprocalOpenRationalField b p) x) = _
  rw [IsScalarTower.algebraMap_apply (ReciprocalBaseRing b p) K (ReciprocalOpenRationalField b p)]
  exact reciprocalOpenFieldEquiv_coefficient b p _

/-- This explicit reciprocal open is exactly the integral closure in the actual function field. -/
def reciprocalOpenIntegralClosureEquiv :
    letI := reciprocalOpenFieldAlgebra b p
    ReciprocalOpenRing b p ≃ₐ[ReciprocalBaseRing b p]
      integralClosure (ReciprocalBaseRing b p) (CurveField b p) := by
  letI := reciprocalOpenFieldAlgebra b p
  let e : ReciprocalOpenRationalField b p ≃ₐ[ReciprocalBaseRing b p] CurveField b p :=
    AlgEquiv.ofRingEquiv (f := (reciprocalOpenFieldEquiv b p).toRingEquiv) (fun _ => rfl)
  exact (Mumford.MonicUnitDerivativeNormalization.integralClosureEquiv (K := K)
    (reciprocalOpenEquation b p) (reciprocalOpenEquation_monic b p)
    (reciprocalOpenEquation_derivative_isUnit b p)).trans e.mapIntegralClosure

#print axioms reciprocalOpenRing_etale
#print axioms reciprocalOpenRing_smooth
#print axioms reciprocalOpenBasis
#print axioms reciprocalOpenFieldAlgebra_map
#print axioms reciprocalOpenIntegralClosureEquiv

end

end Mumford.CyclicPeriodField
