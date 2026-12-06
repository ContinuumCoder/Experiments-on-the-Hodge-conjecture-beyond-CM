import MumfordUpstream.CyclicGaussianRegularDifferential
import MumfordUpstream.CyclicPeriodReciprocalScheme

/-! The reciprocal regular form agrees with dt/y on the actual function field. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Algebra Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.MonicUnitDerivativeNormalization
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable (b : CoverType) (p : IncidenceIndex → ℂ)

private abbrev R := ℂ[X]
private abbrev K := RatFunc ℂ
private abbrev B := ReciprocalBaseRing b p
private abbrev A := ReciprocalOpenRing b p
private abbrev E := CurveField b p

def reciprocalParameterCoordinate : A b p :=
  algebraMap (B b p) (A b p) (algebraMap R (B b p) X)

def reciprocalRootCoordinate : A b p :=
  AdjoinRoot.root (reciprocalOpenEquation b p)

private theorem reciprocalRootCoordinate_isUnit : IsUnit (reciprocalRootCoordinate b p) := by
  apply (isUnit_pow_iff b.coverDegree_ne_zero).mp
  have h : AdjoinRoot.mk (reciprocalOpenEquation b p) (reciprocalOpenEquation b p) = 0 :=
    AdjoinRoot.mk_self
  unfold reciprocalOpenEquation at h
  rw [map_sub, map_pow, AdjoinRoot.mk_C] at h
  change reciprocalRootCoordinate b p ^ b.coverDegree -
    algebraMap (B b p) (A b p) (algebraMap R (B b p) (coverReciprocalPolynomial b p)) = 0 at h
  rw [sub_eq_zero.mp h]
  exact ((IsLocalization.Away.algebraMap_isUnit (S := B b p) (coverReciprocalPolynomial b p))).map
    (algebraMap (B b p) (A b p))

def reciprocalCoveringUnit : (A b p)ˣ :=
  (reciprocalRootCoordinate_isUnit b p).unit

@[simp] theorem reciprocalCoveringUnit_val :
    (reciprocalCoveringUnit b p : A b p) = reciprocalRootCoordinate b p :=
  (reciprocalRootCoordinate_isUnit b p).unit_spec

/-- The reciprocal regular form is -dT/y_infinity. -/
def reciprocalFirstEigenform : Ω[A b p⁄ℂ] :=
  (-(↑(reciprocalCoveringUnit b p)⁻¹ : A b p)) •
    KaehlerDifferential.D ℂ (A b p) (reciprocalParameterCoordinate b p)

variable [Fact (Irreducible (coverPolynomial b p))]

def reciprocalOpenToField : A b p →ₐ[ℂ] E b p where
  toRingHom := (reciprocalOpenFieldEquiv b p).toRingHom.comp
    (toFractionAdjoinRoot (K := K) (reciprocalOpenEquation b p)).toRingHom
  commutes' c := by
    change reciprocalOpenFieldEquiv b p
      (toFractionAdjoinRoot (K := K) (reciprocalOpenEquation b p) (algebraMap ℂ (A b p) c)) =
      algebraMap ℂ (E b p) c
    rw [IsScalarTower.algebraMap_apply ℂ (B b p) (A b p), AlgHom.commutes]
    letI := reciprocalOpenFieldAlgebra b p
    change algebraMap (B b p) (E b p) (algebraMap ℂ (B b p) c) = algebraMap ℂ (E b p) c
    rw [reciprocalOpenFieldAlgebra_map]
    have hC : algebraMap (B b p) K (algebraMap ℂ (B b p) c) = algebraMap ℂ K c := by
      rw [IsScalarTower.algebraMap_apply ℂ R (B b p), ← IsScalarTower.algebraMap_apply R (B b p) K,
        ← IsScalarTower.algebraMap_apply ℂ R K]
    rw [hC, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply ℂ K (E b p)]

private theorem reciprocalOpenToField_root :
    reciprocalOpenToField b p (reciprocalRootCoordinate b p) =
      reciprocalCoveringCoordinate b p := by
  change reciprocalOpenFieldEquiv b p
    (toFractionAdjoinRoot (K := K) (reciprocalOpenEquation b p)
      (AdjoinRoot.mk (reciprocalOpenEquation b p) X)) = _
  rw [toFractionAdjoinRoot_mk, map_X, AdjoinRoot.mk_X, reciprocalOpenFieldEquiv_root]

private theorem reciprocalOpenToField_base (q : B b p) :
    reciprocalOpenToField b p (algebraMap (B b p) (A b p) q) =
      algebraMap K (E b p) (reciprocalRatFunc (algebraMap (B b p) K q)) := by
  change reciprocalOpenFieldEquiv b p
    (toFractionAdjoinRoot (K := K) (reciprocalOpenEquation b p)
      (algebraMap (B b p) (A b p) q)) = _
  rw [AlgHom.commutes]
  exact reciprocalOpenFieldAlgebra_map b p q

private theorem reciprocalOpenToField_parameter :
    reciprocalOpenToField b p (reciprocalParameterCoordinate b p) =
      ((algebraMap K (E b p)) RatFunc.X)⁻¹ := by
  rw [reciprocalParameterCoordinate, reciprocalOpenToField_base,
    ← IsScalarTower.algebraMap_apply R (B b p) K, RatFunc.algebraMap_X, reciprocalRatFunc_X, map_inv₀]

private theorem reciprocalOpenToField_invRoot :
    reciprocalOpenToField b p (↑(reciprocalCoveringUnit b p)⁻¹ : A b p) =
      (reciprocalCoveringCoordinate b p)⁻¹ := by
  have h := congrArg (reciprocalOpenToField b p) (Units.inv_mul (reciprocalCoveringUnit b p))
  rw [map_mul, map_one, reciprocalCoveringUnit_val, reciprocalOpenToField_root] at h
  exact eq_inv_of_mul_eq_one_left h

/-- The form on the actual infinity neighbourhood pulls back to the
same meromorphic differential as the finite Gaussian and unbranched charts. -/
theorem reciprocalFirstEigenform_toField :
    kaehlerChartPullback (reciprocalOpenToField b p) (reciprocalFirstEigenform b p) =
      firstDifferential b p := by
  rw [reciprocalFirstEigenform, kaehlerChartPullback_smul, kaehlerChartPullback_D,
    map_neg, reciprocalOpenToField_invRoot, reciprocalOpenToField_parameter,
    Derivation.leibniz_inv, smul_smul, firstDifferential]
  let t := (algebraMap K (E b p)) RatFunc.X
  let y := coveringCoordinate b p
  have ht : t ≠ 0 := (map_ne_zero_iff _ (algebraMap K (E b p)).injective).mpr RatFunc.X_ne_zero
  have hy : y ≠ 0 := coveringCoordinate_ne_zero b p
  have hc : -(y/t^2)⁻¹ * -(t⁻¹)^2 = y⁻¹ := by field_simp
  change (-(y/t^2)⁻¹ * -(t⁻¹)^2) • KaehlerDifferential.D ℂ (E b p) t =
    y⁻¹ • KaehlerDifferential.D ℂ (E b p) (algebraMap K (E b p) (algebraMap R K X))
  rw [hc, RatFunc.algebraMap_X]

private def reciprocalFirstBranchPolynomial : R :=
  ∏ i : Fin 4, (1 - C (p (.inl i)) * X)

/-- The opposite eigenforms on the actual infinity chart. Their coefficients
are polynomials in the inverse parameter and the inverse (unit) cover coordinate. -/
def reciprocalOppositeForm (j : Fin 5) : Ω[A b p⁄ℂ] :=
  (-(reciprocalParameterCoordinate b p ^ (4 - (j : ℕ)) *
      (algebraMap R (A b p) (reciprocalFirstBranchPolynomial p)) ^ (b.firstExponent - 1) *
      (↑(reciprocalCoveringUnit b p)⁻¹ : A b p) ^ (b.coverDegree - 1))) •
    KaehlerDifferential.D ℂ (A b p) (reciprocalParameterCoordinate b p)

private theorem reciprocalOpenToField_algebraMap (f : R) :
    reciprocalOpenToField b p (algebraMap R (A b p) f) =
      aeval (((algebraMap K (E b p)) RatFunc.X)⁻¹) f := by
  have h : (reciprocalOpenToField b p).comp (IsScalarTower.toAlgHom ℂ R (A b p)) =
      aeval (((algebraMap K (E b p)) RatFunc.X)⁻¹) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, aeval_X]
    exact reciprocalOpenToField_parameter b p
  exact AlgHom.congr_fun h f

private theorem reciprocalFirstBranchPolynomial_aeval_inv (t : E b p) (ht : t ≠ 0) :
    aeval t⁻¹ (reciprocalFirstBranchPolynomial p) =
      aeval t (firstBranchPolynomial p) / t^4 := by
  rw [reciprocalFirstBranchPolynomial, firstBranchPolynomial, map_prod, map_prod]
  simp only [map_sub, map_mul, aeval_C, aeval_X, map_one]
  rw [← show (∏ _ : Fin 4, t) = t^4 by simp, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  field_simp [ht]

private theorem reciprocalOpposite_scalar (c : CoverType) (j : Fin 5)
    {L : Type*} [Field L] {t y q : L} (ht : t ≠ 0) (hy : y ≠ 0) :
    -(t⁻¹ ^ (4 - (j : ℕ)) * (q/t^4) ^ (c.firstExponent - 1) *
      (y/t^2)⁻¹ ^ (c.coverDegree - 1)) * -(t⁻¹)^2 =
      t ^ (j : ℕ) * q ^ (c.firstExponent - 1) / y ^ (c.coverDegree - 1) := by
  cases c <;> fin_cases j <;>
    simp only [CoverType.firstExponent, CoverType.coverDegree, Nat.reduceSub,
      pow_zero, pow_one] <;> field_simp [ht, hy]

/-- On the original function field, every regular reciprocal representative is
the corresponding paper eigendifferential. -/
theorem reciprocalOppositeForm_toField (j : Fin 5) :
    kaehlerChartPullback (reciprocalOpenToField b p) (reciprocalOppositeForm b p j) =
      oppositeDifferential b p j := by
  let t := (algebraMap K (E b p)) RatFunc.X
  let y := coveringCoordinate b p
  let q := algebraMap R (E b p) (firstBranchPolynomial p)
  have ht : t ≠ 0 := (map_ne_zero_iff _ (algebraMap K (E b p)).injective).mpr RatFunc.X_ne_zero
  have hy : y ≠ 0 := coveringCoordinate_ne_zero b p
  have he : (aeval t : R →ₐ[ℂ] E b p) = IsScalarTower.toAlgHom ℂ R (E b p) := by
    apply Polynomial.algHom_ext
    rw [aeval_X]
    change t = algebraMap R (E b p) X
    rw [IsScalarTower.algebraMap_apply R K (E b p), RatFunc.algebraMap_X]
  rw [reciprocalOppositeForm, kaehlerChartPullback_smul, kaehlerChartPullback_D,
    map_neg, map_mul, map_mul, map_pow, map_pow, map_pow,
    reciprocalOpenToField_parameter, reciprocalOpenToField_algebraMap,
    reciprocalFirstBranchPolynomial_aeval_inv b p t ht, he, reciprocalOpenToField_invRoot,
    Derivation.leibniz_inv, smul_smul, oppositeDifferential]
  change (-(t⁻¹ ^ (4 - (j : ℕ)) * (q/t^4) ^ (b.firstExponent - 1) *
      (y/t^2)⁻¹ ^ (b.coverDegree - 1)) * -(t⁻¹)^2) • KaehlerDifferential.D ℂ (E b p) t = _
  rw [reciprocalOpposite_scalar b j ht hy]
  congr 1
  unfold q oppositeNumerator
  simp only [map_mul, map_pow]
  unfold t
  rw [IsScalarTower.algebraMap_apply R K (E b p) X, RatFunc.algebraMap_X]

section Gaussian

variable (q : IncidenceIndex → ℂ) (hq : Function.Injective q)
variable [Fact (Irreducible (coverPolynomial .gaussian q))]

/-- The actual finite Gaussian representative has the same function-field
image as the reciprocal regular representative, including its sign. -/
theorem gaussianFiniteFirstEigenform_toField :
    kaehlerChartPullback ((Mumford.CyclicGaussianAffineNormalization.affineToField q).restrictScalars ℂ)
      (gaussianFiniteFirstEigenform q hq) = firstDifferential .gaussian q := by
  let ϕ := (Mumford.CyclicGaussianAffineNormalization.affineToField q).restrictScalars ℂ
  let y := coveringCoordinate .gaussian q
  have hy : y ≠ 0 := coveringCoordinate_ne_zero .gaussian q
  have hr : ϕ (gaussianAffineCoveringCoordinate q) = y := by
    change (Mumford.CyclicGaussianAffineNormalization.affineToField q)
      (AdjoinRoot.root (Mumford.CyclicGaussianAffineNormalization.gaussianAffinePolynomial q)) = AdjoinRoot.root _
    simp [Mumford.CyclicGaussianAffineNormalization.affineToField, AdjoinRoot.mapAlgHom]
  have ht : KaehlerDifferential.D ℂ (E .gaussian q) (ϕ (gaussianAffineParameter q)) = dt .gaussian q := by
    change KaehlerDifferential.D ℂ (E .gaussian q)
      ((Mumford.CyclicGaussianAffineNormalization.affineToField q)
        (algebraMap R (Mumford.CyclicGaussianAffineNormalization.GaussianAffineRing q) X)) = _
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R K (E .gaussian q)]
    rfl
  apply hy.isUnit.smul_left_cancel.mp
  have h := congrArg (kaehlerChartPullback ϕ) (gaussianFiniteFirstEigenform_mul_root q hq)
  rw [kaehlerChartPullback_smul, kaehlerChartPullback_D, hr, ht] at h
  change y • kaehlerChartPullback ϕ (gaussianFiniteFirstEigenform q hq) = _
  rw [h, firstDifferential, smul_smul, mul_inv_cancel₀ hy, one_smul]

/-- The regular Gaussian representatives on the finite chart are the
opposite eigendifferentials on the original function field. -/
theorem gaussianFiniteOppositeForm_toField (j : Fin 5) :
    kaehlerChartPullback ((Mumford.CyclicGaussianAffineNormalization.affineToField q).restrictScalars ℂ)
      (gaussianFiniteOppositeForm q hq j) = oppositeDifferential .gaussian q j := by
  let ϕ := (Mumford.CyclicGaussianAffineNormalization.affineToField q).restrictScalars ℂ
  let y := coveringCoordinate .gaussian q
  have hy : y ≠ 0 := coveringCoordinate_ne_zero .gaussian q
  have hr : ϕ (gaussianAffineCoveringCoordinate q) = y := by
    change (Mumford.CyclicGaussianAffineNormalization.affineToField q)
      (AdjoinRoot.root (Mumford.CyclicGaussianAffineNormalization.gaussianAffinePolynomial q)) = AdjoinRoot.root _
    simp [Mumford.CyclicGaussianAffineNormalization.affineToField, AdjoinRoot.mapAlgHom]
  have ht : ϕ (gaussianAffineParameter q) = algebraMap R (E .gaussian q) X := by
    exact AlgHom.commutes (Mumford.CyclicGaussianAffineNormalization.affineToField q) X
  have h : y^3 • kaehlerChartPullback ϕ (gaussianFiniteCubeDenominatorForm q hq) =
      dt .gaussian q := by
    have hd := congrArg (kaehlerChartPullback ϕ) (gaussianFiniteCubeDenominatorForm_mul_rootCube q hq)
    rw [kaehlerChartPullback_smul, kaehlerChartPullback_D, map_pow, hr, ht] at hd
    rw [IsScalarTower.algebraMap_apply R K (E .gaussian q)] at hd
    exact hd
  have hbase : kaehlerChartPullback ϕ (gaussianFiniteCubeDenominatorForm q hq) =
      (y^3)⁻¹ • dt .gaussian q := by
    apply (pow_ne_zero 3 hy).isUnit.smul_left_cancel.mp
    rw [h, smul_smul, mul_inv_cancel₀ (pow_ne_zero 3 hy), one_smul]
  rw [gaussianFiniteOppositeForm, kaehlerChartPullback_smul, map_pow, ht, hbase,
    oppositeDifferential, smul_smul]
  simp [oppositeNumerator, CoverType.firstExponent, CoverType.coverDegree, div_eq_mul_inv, y]

#print axioms gaussianFiniteOppositeForm_toField
#print axioms gaussianFiniteFirstEigenform_toField

end Gaussian

#print axioms reciprocalOppositeForm_toField
#print axioms reciprocalFirstEigenform_toField

end

end MumfordUpstream.CyclicPeriodCompactCurve
