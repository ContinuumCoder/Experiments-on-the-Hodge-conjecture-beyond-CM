import Mumford.CyclicPeriodUnbranchedAlgebra
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! The unbranched part of the normalization is the given monic Kummer algebra. -/

namespace Mumford.CyclicPeriodField

open Polynomial Algebra Mumford.Cubic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (b : CoverType) (p : IncidenceIndex → ℂ)

private theorem branchUnitInRatFunc :
    IsUnit (algebraMap ℂ[X] (RatFunc ℂ) (coverBranchPolynomial b p)) :=
  (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr
    (coverBranchPolynomial_ne_zero b p) |>.isUnit

instance unbranchedBase_ratFuncAlgebra : Algebra (UnbranchedBaseRing b p) (RatFunc ℂ) :=
  (IsLocalization.Away.lift (coverBranchPolynomial b p) (branchUnitInRatFunc b p)).toAlgebra

set_option backward.isDefEq.respectTransparency true in
instance unbranchedBase_ratFuncTower : IsScalarTower ℂ[X] (UnbranchedBaseRing b p) (RatFunc ℂ) := by
  refine IsScalarTower.of_algebraMap_eq (R := ℂ[X]) (S := UnbranchedBaseRing b p) (A := RatFunc ℂ) ?_
  intro x
  exact (IsLocalization.Away.lift_eq (S := UnbranchedBaseRing b p) (coverBranchPolynomial b p)
    (branchUnitInRatFunc b p) x).symm

private instance unbranchedBase_isFractionRing : IsFractionRing (UnbranchedBaseRing b p) (RatFunc ℂ) :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (.powers (coverBranchPolynomial b p))
    (UnbranchedBaseRing b p) (RatFunc ℂ)

private instance unbranchedBase_isIntegrallyClosed : IsIntegrallyClosed (UnbranchedBaseRing b p) :=
  isIntegrallyClosed_of_isLocalization (UnbranchedBaseRing b p)
    (.powers (coverBranchPolynomial b p)) (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr (coverBranchPolynomial_ne_zero b p)))

private theorem unbranchedEquation_map :
    (unbranchedEquation b p).map (algebraMap (UnbranchedBaseRing b p) (RatFunc ℂ)) =
      coverPolynomial b p := by
  have hr : (unbranchedRadicand b p : UnbranchedBaseRing b p) =
      algebraMap ℂ[X] (UnbranchedBaseRing b p) (coverBranchPolynomial b p) :=
    (IsLocalization.Away.algebraMap_isUnit (S := UnbranchedBaseRing b p)
      (coverBranchPolynomial b p)).unit_spec
  change (X ^ b.coverDegree - C (unbranchedRadicand b p : UnbranchedBaseRing b p) :
    (UnbranchedBaseRing b p)[X]).map _ = coverPolynomial b p
  simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, coverPolynomial, hr]
  rw [← IsScalarTower.algebraMap_apply]

/-- The canonical coordinate map sends the adjoined root to the Kummer
coordinate in the original function field. -/
def unbranchedToPeriodField : UnbranchedCoverRing b p →ₐ[UnbranchedBaseRing b p] CurveField b p :=
  AdjoinRoot.mapAlgHom (Algebra.ofId _ _) (unbranchedEquation b p) (coverPolynomial b p)
    (dvd_of_eq (unbranchedEquation_map b p).symm)

theorem unbranchedToPeriodField_root :
    unbranchedToPeriodField b p (AdjoinRoot.root (unbranchedEquation b p)) =
      coveringCoordinate b p :=
  AdjoinRoot.map_root _ _ _ (dvd_of_eq (unbranchedEquation_map b p).symm)

private theorem unbranchedToPeriodField_mk (q : (UnbranchedBaseRing b p)[X]) :
    unbranchedToPeriodField b p (AdjoinRoot.mk (unbranchedEquation b p) q) =
      AdjoinRoot.mk (coverPolynomial b p) (q.map (algebraMap _ _)) := by
  have h : (unbranchedToPeriodField b p).toRingHom.comp (AdjoinRoot.mk (unbranchedEquation b p)) =
      (AdjoinRoot.mk (coverPolynomial b p)).comp (mapRingHom (algebraMap _ _)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [unbranchedToPeriodField, AdjoinRoot.mk_C]
    · change unbranchedToPeriodField b p (AdjoinRoot.root (unbranchedEquation b p)) =
        AdjoinRoot.mk (coverPolynomial b p)
          ((X : (UnbranchedBaseRing b p)[X]).map (algebraMap _ _))
      rw [map_X, AdjoinRoot.mk_X]
      exact unbranchedToPeriodField_root b p
  exact RingHom.congr_fun h q

theorem unbranchedToPeriodField_injective :
    Function.Injective (unbranchedToPeriodField b p) := by
  apply (injective_iff_map_eq_zero (unbranchedToPeriodField b p)).mpr
  intro x hx
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [unbranchedToPeriodField_mk, AdjoinRoot.mk_eq_zero] at hx
  let f := unbranchedEquation b p
  have hf : f.Monic := unbranchedEquation_monic b p
  rw [AdjoinRoot.mk_eq_zero, ← modByMonic_eq_zero_iff_dvd hf]
  apply Polynomial.map_injective (algebraMap (UnbranchedBaseRing b p) (RatFunc ℂ))
    (IsFractionRing.injective (UnbranchedBaseRing b p) (RatFunc ℂ))
  rw [Polynomial.map_zero, map_modByMonic _ hf]
  change q.map (algebraMap _ _) %ₘ ((unbranchedEquation b p).map (algebraMap _ _)) = 0
  rw [unbranchedEquation_map]
  exact (modByMonic_eq_zero_iff_dvd (monic_X_pow_sub_C _ b.coverDegree_ne_zero)).mpr hx

private theorem integral_mem_unbranchedRange {x : CurveField b p}
    (hx : IsIntegral (UnbranchedBaseRing b p) x) : ∃ y, unbranchedToPeriodField b p y = x := by
  let R := UnbranchedBaseRing b p
  let f := unbranchedEquation b p
  let g := coverPolynomial b p
  let φ : (RatFunc ℂ)[X] →ₐ[R] CurveField b p := (AdjoinRoot.mkₐ g).restrictScalars R
  have hcoeff (i : ℕ) : IsIntegral R (g.coeff i) := by
    change IsIntegral R ((coverPolynomial b p).coeff i)
    rw [← unbranchedEquation_map b p, coeff_map]
    exact isIntegral_algebraMap
  have hφ : Function.Surjective φ := AdjoinRoot.mk_surjective
  have hker : RingHom.ker φ.toRingHom = Ideal.span {g} := Ideal.mk_ker
  obtain ⟨q, hq, hqcoeff⟩ := exists_derivative_mul_eq_and_isIntegral_coeff hφ
    (monic_X_pow_sub_C _ b.coverDegree_ne_zero) hcoeff hker hx
  have hlift (i : ℕ) : ∃ a : R, algebraMap R (RatFunc ℂ) a = q.coeff i :=
    IsIntegrallyClosed.isIntegral_iff.mp (hqcoeff i)
  choose a ha using hlift
  let q' : R[X] := ∑ i ∈ q.support, monomial i (a i)
  have hq' : q'.map (algebraMap R (RatFunc ℂ)) = q := by
    simp_rw [q', Polynomial.map_sum, map_monomial, ha, ← as_sum_support]
  obtain ⟨u, hu⟩ := unbranchedEquation_derivative_isUnit b p
  have hder : unbranchedToPeriodField b p (u : UnbranchedCoverRing b p) = φ g.derivative := by
    rw [hu, unbranchedToPeriodField_mk, ← derivative_map, unbranchedEquation_map]
    rfl
  have himage : unbranchedToPeriodField b p (AdjoinRoot.mk f q') = φ g.derivative * x := by
    rw [unbranchedToPeriodField_mk, hq']
    exact hq.symm
  refine ⟨(↑u⁻¹ : UnbranchedCoverRing b p) * AdjoinRoot.mk f q', ?_⟩
  rw [map_mul, himage, ← hder, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

/-- The unbranched Kummer algebra equals the integral closure of the
localized parameter ring in the actual period function field. -/
def unbranchedIntegralClosureEquiv :
    UnbranchedCoverRing b p ≃ₐ[UnbranchedBaseRing b p]
      integralClosure (UnbranchedBaseRing b p) (CurveField b p) := by
  haveI := AdjoinRoot.isIntegral_of_monic (unbranchedEquation_monic b p)
  let F := AlgHom.codRestrict (unbranchedToPeriodField b p)
    (integralClosure (UnbranchedBaseRing b p) (CurveField b p)) fun y => by
      rw [mem_integralClosure_iff]
      exact (Algebra.IsIntegral.isIntegral y).map (unbranchedToPeriodField b p)
  refine AlgEquiv.ofBijective F ⟨?_, ?_⟩
  · intro x y h
    exact unbranchedToPeriodField_injective b p (congrArg Subtype.val h)
  · intro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := integral_mem_unbranchedRange b p hx
    exact ⟨y, Subtype.ext hy⟩

theorem unbranchedIntegralClosureEquiv_apply_val (x : UnbranchedCoverRing b p) :
    ((unbranchedIntegralClosureEquiv b p x :
      integralClosure (UnbranchedBaseRing b p) (CurveField b p)) : CurveField b p) =
      unbranchedToPeriodField b p x := rfl

#print axioms unbranchedIntegralClosureEquiv

end

end Mumford.CyclicPeriodField
