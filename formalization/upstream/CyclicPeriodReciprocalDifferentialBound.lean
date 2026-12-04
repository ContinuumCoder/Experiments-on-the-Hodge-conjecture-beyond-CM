import MumfordUpstream.CyclicReciprocalRegularDifferential

/-! A regular differential on the reciprocal chart imposes a local
regularity condition on its rational coefficient at infinity. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Algebra Polynomial TensorProduct Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.MonicUnitDerivativeNormalization
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev R := ℂ[X]
private abbrev K := RatFunc ℂ
private abbrev B := ReciprocalBaseRing
private abbrev A := ReciprocalOpenRing
private abbrev E (b : CoverType) (p : IncidenceIndex → ℂ) := CurveField b p

variable (b : CoverType) (p : IncidenceIndex → ℂ)

private def etaleCoordinate
    (S T : Type*) [CommRing S] [CommRing T] [Algebra ℂ S] [Algebra ℂ T]
    [Algebra S T] [IsScalarTower ℂ S T] [Algebra.FormallyEtale S T]
    (e : Ω[S⁄ℂ] ≃ₗ[S] S) : Ω[T⁄ℂ] ≃ₗ[T] T :=
  (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ S T).symm.trans
    ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl T T) e).trans
      (TensorProduct.AlgebraTensorModule.rid (R := S) (A := T) (M := T)))

private theorem etaleCoordinate_D
    (S T : Type*) [CommRing S] [CommRing T] [Algebra ℂ S] [Algebra ℂ T]
    [Algebra S T] [IsScalarTower ℂ S T] [Algebra.FormallyEtale S T]
    (e : Ω[S⁄ℂ] ≃ₗ[S] S) (s : S) :
    etaleCoordinate S T e (KaehlerDifferential.D ℂ T (algebraMap S T s)) =
      algebraMap S T (e (KaehlerDifferential.D ℂ S s)) := by
  simp [etaleCoordinate,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, Algebra.smul_def]

local instance : Algebra.Etale R (B b p) :=
  Algebra.Etale.of_isLocalizationAway (coverReciprocalPolynomial b p)

local instance : Algebra.Etale (B b p) (A b p) := reciprocalOpenRing_etale b p

/-- The absolute differentials on the actual reciprocal étale chart are free
of rank one, using the differential of its base coordinate. -/
def reciprocalDifferentialCoordinate : Ω[A b p⁄ℂ] ≃ₗ[A b p] A b p :=
  etaleCoordinate (B b p) (A b p)
    (etaleCoordinate R (B b p) (KaehlerDifferential.polynomialEquiv ℂ))

theorem reciprocalDifferentialCoordinate_ds :
    reciprocalDifferentialCoordinate b p
      (KaehlerDifferential.D ℂ (A b p) (reciprocalParameterCoordinate b p)) = 1 := by
  rw [reciprocalDifferentialCoordinate, reciprocalParameterCoordinate,
    etaleCoordinate_D, etaleCoordinate_D, KaehlerDifferential.polynomialEquiv_D,
    derivative_X, map_one, map_one]

theorem reciprocalDifferential_eq_scalar_ds (ω : Ω[A b p⁄ℂ]) :
    ω = reciprocalDifferentialCoordinate b p ω •
      KaehlerDifferential.D ℂ (A b p) (reciprocalParameterCoordinate b p) := by
  apply (reciprocalDifferentialCoordinate b p).injective
  rw [map_smul, reciprocalDifferentialCoordinate_ds, smul_eq_mul, mul_one]

private theorem reciprocalRatFunc_involutive' : Function.Involutive reciprocalRatFunc := by
  have h : reciprocalRatFunc.toRingHom.comp reciprocalRatFunc.toRingHom = RingHom.id K := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, RingHom.id_apply, RatFunc.algebraMap_C]
      change reciprocalRatFunc (reciprocalRatFunc (algebraMap ℂ K c)) = algebraMap ℂ K c
      rw [AlgEquiv.commutes, AlgEquiv.commutes]
    · simp only [RingHom.comp_apply, RingHom.id_apply, RatFunc.algebraMap_X]
      change reciprocalRatFunc (reciprocalRatFunc RatFunc.X) = RatFunc.X
      rw [reciprocalRatFunc_X, map_inv₀, reciprocalRatFunc_X, inv_inv]
  intro c
  exact RingHom.congr_fun h c

variable [Fact (Irreducible (coverPolynomial b p))]

private theorem reciprocalField_scalar (f : K) :
    reciprocalOpenFieldEquiv b p (algebraMap K (ReciprocalOpenRationalField b p) f) =
      algebraMap K (E b p) (reciprocalRatFunc f) := by
  rw [reciprocalOpenFieldEquiv, AlgEquiv.trans_apply]
  change reciprocalCurveFieldEquiv b p
    ((AdjoinRoot.mapAlgEquiv reciprocalRatFunc _ _ _) (AdjoinRoot.of _ f)) = _
  simp [AdjoinRoot.mapAlgEquiv, AdjoinRoot.algebraMap_eq]
  exact (reciprocalCurveFieldEquiv b p).commutes (reciprocalRatFunc f)

private theorem reciprocalToField_root :
    reciprocalOpenToField b p (reciprocalRootCoordinate b p) =
      reciprocalCoveringCoordinate b p := by
  rw [reciprocalOpenToField, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  change reciprocalOpenFieldEquiv b p
    (toFractionAdjoinRoot (K := K) (reciprocalOpenEquation b p)
      (AdjoinRoot.mk (reciprocalOpenEquation b p) X)) = _
  rw [toFractionAdjoinRoot_mk, map_X, AdjoinRoot.mk_X, reciprocalOpenFieldEquiv_root]

private theorem reciprocalToField_parameter :
    reciprocalOpenToField b p (reciprocalParameterCoordinate b p) =
      ((algebraMap K (E b p)) RatFunc.X)⁻¹ := by
  rw [reciprocalOpenToField, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  change reciprocalOpenFieldEquiv b p
    (toFractionAdjoinRoot (K := K) (reciprocalOpenEquation b p)
      (algebraMap (B b p) (A b p) (algebraMap R (B b p) X))) = _
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply (B b p) K (ReciprocalOpenRationalField b p),
    reciprocalField_scalar, ← IsScalarTower.algebraMap_apply R (B b p) K,
    RatFunc.algebraMap_X, reciprocalRatFunc_X, map_inv₀]

/-- A regular one-form on the actual reciprocal chart is determined by its
image in the original function field. -/
theorem reciprocalOpenDifferential_toField_injective :
    Function.Injective (kaehlerChartPullback (reciprocalOpenToField b p)) := by
  let φ := reciprocalOpenToField b p
  let E₀ := reciprocalDifferentialCoordinate b p
  let t := (algebraMap K (E b p)) RatFunc.X
  have ht : t ≠ 0 := (map_ne_zero_iff _ (algebraMap K (E b p)).injective).mpr RatFunc.X_ne_zero
  have hφ : Function.Injective φ := by
    change Function.Injective (reciprocalOpenGenericFieldMap b p)
    exact Subtype.val_injective.comp (reciprocalOpenIntegralClosureEquiv b p).injective
  have hFormula (a : Ω[A b p⁄ℂ]) :
      curveDifferentialCoordinate b p (kaehlerChartPullback φ a) =
        φ (E₀ a) * -(t⁻¹)^2 := by
    conv_lhs => rw [reciprocalDifferential_eq_scalar_ds b p a]
    rw [kaehlerChartPullback_smul, kaehlerChartPullback_D, reciprocalToField_parameter,
      Derivation.leibniz_inv, smul_smul]
    change curveDifferentialCoordinate b p ((φ (E₀ a) * -(t⁻¹)^2) • dt b p) = _
    rw [map_smul, curveDifferentialCoordinate_dt, smul_eq_mul, mul_one]
  intro a c hac
  apply E₀.injective
  apply hφ
  apply mul_right_cancel₀ (neg_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero ht)))
  exact (hFormula a).symm.trans
    ((congrArg (curveDifferentialCoordinate b p) hac).trans (hFormula c))

/-- A function in the reciprocal chart whose image is a rational base
function already belongs to the localized reciprocal base ring. -/
theorem reciprocalChart_base_membership (x : A b p) (g : K)
    (h : reciprocalOpenToField b p x = algebraMap K (E b p) (reciprocalRatFunc g)) :
    ∃ q : B b p, algebraMap (B b p) K q = g := by
  let F := ReciprocalOpenRationalField b p
  let j := IsScalarTower.toAlgHom (B b p) K F
  let φ := toFractionAdjoinRoot (K := K) (reciprocalOpenEquation b p)
  let : Nontrivial F := (reciprocalOpenFieldEquiv b p).symm.injective.nontrivial
  have hj : Function.Injective j := (algebraMap K F).injective
  have heq : φ x = j g := by
    apply (reciprocalOpenFieldEquiv b p).injective
    rw [show reciprocalOpenFieldEquiv b p (φ x) = reciprocalOpenToField b p x from rfl]
    exact h.trans (reciprocalField_scalar b p g).symm
  have hi : IsIntegral (B b p) (φ x) :=
    ((AdjoinRoot.isIntegral_of_monic (reciprocalOpenEquation_monic b p)).isIntegral x).map φ
  have hg : IsIntegral (B b p) g := (isIntegral_algHom_iff j hj).mp (heq ▸ hi)
  let : IsFractionRing (B b p) K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (.powers (coverReciprocalPolynomial b p)) (B b p) K
  let : IsIntegrallyClosed (B b p) :=
    isIntegrallyClosed_of_isLocalization (B b p) (.powers (coverReciprocalPolynomial b p))
      (Submonoid.powers_le.mpr
        (mem_nonZeroDivisors_iff_ne_zero.mpr (coverReciprocalPolynomial_ne_zero b p)))
  exact IsIntegrallyClosed.algebraMap_eq_of_integral hg

/-- If a native reciprocal-chart differential has generic expression
`f(t) dt / y^k`, then `s^(2k-2) f(s⁻¹)` is regular on its reciprocal base. -/
theorem reciprocalDifferential_coefficient_membership (ω : Ω[A b p⁄ℂ])
    (f : K) {k : ℕ} (hk : 0 < k)
    (hω : kaehlerChartPullback (reciprocalOpenToField b p) ω =
      (algebraMap K (E b p) f / coveringCoordinate b p ^ k) • dt b p) :
    ∃ q : B b p, algebraMap (B b p) K q =
      RatFunc.X ^ (2*k - 2) * reciprocalRatFunc f := by
  let a := reciprocalDifferentialCoordinate b p ω
  let φ := reciprocalOpenToField b p
  let t := (algebraMap K (E b p)) RatFunc.X
  let y := coveringCoordinate b p
  let c := algebraMap K (E b p) f
  have ht : t ≠ 0 := (map_ne_zero_iff _ (algebraMap K (E b p)).injective).mpr RatFunc.X_ne_zero
  have hy : y ≠ 0 := coveringCoordinate_ne_zero b p
  have ha : φ a * -(t⁻¹)^2 = c / y^k := by
    rw [reciprocalDifferential_eq_scalar_ds b p ω, kaehlerChartPullback_smul,
      kaehlerChartPullback_D, reciprocalToField_parameter, Derivation.leibniz_inv,
      smul_smul] at hω
    change (φ a * -(t⁻¹)^2) • dt b p = (c / y^k) • dt b p at hω
    have h := congrArg (curveDifferentialCoordinate b p) hω
    simpa only [map_smul, curveDifferentialCoordinate_dt, smul_eq_mul, mul_one] using h
  have hA : φ a = -(c / y^k * t^2) := by
    apply mul_right_cancel₀ (neg_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero ht)))
    rw [ha]
    field_simp
  let g : K := RatFunc.X ^ (2*k - 2) * reciprocalRatFunc f
  apply reciprocalChart_base_membership b p (-(a * reciprocalRootCoordinate b p ^ k)) g
  rw [map_neg, map_mul, map_pow, reciprocalToField_root]
  change -(φ a * (y/t^2)^k) = algebraMap K (E b p) (reciprocalRatFunc g)
  have hpow : 2*k - 2 + 2 = 2*k := by omega
  have htpow : t^(2*k) = t^(2*k - 2) * t^2 := by
    rw [← pow_add, hpow]
  have hg : algebraMap K (E b p) (reciprocalRatFunc g) = (t⁻¹)^(2*k - 2) * c := by
    dsimp [g]
    rw [map_mul, map_pow, reciprocalRatFunc_X, reciprocalRatFunc_involutive' f,
      map_mul, map_pow, map_inv₀]
    rfl
  rw [hA, hg, div_pow, ← pow_mul, htpow, inv_pow]
  field_simp

#print axioms reciprocalDifferentialCoordinate_ds
#print axioms reciprocalChart_base_membership
#print axioms reciprocalDifferential_coefficient_membership
#print axioms reciprocalOpenDifferential_toField_injective

end
