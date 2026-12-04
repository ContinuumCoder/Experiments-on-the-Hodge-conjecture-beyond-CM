import MumfordUpstream.CyclicGaussianRegularDifferential
import Mumford.CyclicPeriodExactDifferential

/-! Finite-chart coefficient bounds for the two primitive Gaussian characters. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Algebra Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.CyclicGaussianAffineNormalization Mumford.CyclicGaussianIntegralCoefficients
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable (p : IncidenceIndex → ℂ)
variable [Fact (Irreducible (coverPolynomial .gaussian p))]

private abbrev R := ℂ[X]
private abbrev K := RatFunc ℂ
private abbrev A := GaussianAffineRing p
private abbrev E := CurveField .gaussian p
private abbrev F := affineToField p
private abbrev y := coveringCoordinate .gaussian p
private abbrev δ := curveFieldDerivative .gaussian p
private abbrev e := curveDifferentialCoordinate .gaussian p

omit [Fact (Irreducible (coverPolynomial .gaussian p))] in
private theorem gaussianAffineRoot_toField :
    F p (AdjoinRoot.root (gaussianAffinePolynomial p)) = y p := by
  change affineToField p (AdjoinRoot.root (gaussianAffinePolynomial p)) = AdjoinRoot.root _
  simp [affineToField, AdjoinRoot.mapAlgHom]

private theorem gaussianFieldDerivative_polynomial (q : R) :
    δ p (algebraMap R (E p) q) = algebraMap R (E p) q.derivative := by
  rw [IsScalarTower.algebraMap_apply R K (E p), curveFieldDerivative_algebraMap,
    ratFuncDerivative_polynomial, ← IsScalarTower.algebraMap_apply]

private theorem gaussianFieldDerivative_pow_clear :
    y p ^ 3 * δ p (y p) =
      algebraMap R (E p) (C (4 : ℂ)⁻¹ * (coverBranchPolynomial .gaussian p).derivative) := by
  have hy4 : y p ^ 4 = algebraMap R (E p) (coverBranchPolynomial .gaussian p) := by
    rw [IsScalarTower.algebraMap_apply R K (E p)]
    exact coveringCoordinate_pow .gaussian p
  have h := congrArg (δ p) hy4
  rw [Derivation.leibniz_pow, gaussianFieldDerivative_polynomial] at h
  have h4 : (4 : E p) * (y p ^ 3 * δ p (y p)) =
      algebraMap R (E p) (coverBranchPolynomial .gaussian p).derivative := by
    simpa only [Nat.reduceSub, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, mul_assoc] using h
  have hc : algebraMap R (E p) (C (4 : ℂ)⁻¹) = (4 : E p)⁻¹ := by
    change algebraMap R (E p) (algebraMap ℂ R ((4 : ℂ)⁻¹)) = _
    rw [← IsScalarTower.algebraMap_apply ℂ R (E p), map_inv₀, map_ofNat]
  have hne4 : (4 : E p) ≠ 0 := by
    have h := (algebraMap ℂ (E p)).injective.ne (show (4 : ℂ) ≠ 0 by norm_num)
    simpa only [map_ofNat, map_zero] using h
  apply mul_left_cancel₀ hne4
  rw [h4, map_mul, hc, ← mul_assoc, mul_inv_cancel₀ hne4, one_mul]

private theorem gaussianFiniteDerivative_cubeCleared (x : A p) :
    ∃ a : A p, F p a = y p ^ 3 * δ p (F p x) := by
  let m := AdjoinRoot.mk (gaussianAffinePolynomial p)
  have hC (q : R) : ∃ a : A p, F p a = y p ^ 3 * δ p (F p (m (C q))) := by
    refine ⟨AdjoinRoot.root (gaussianAffinePolynomial p) ^ 3 *
      algebraMap R (A p) q.derivative, ?_⟩
    rw [map_mul, map_pow, gaussianAffineRoot_toField, AlgHom.commutes]
    dsimp only [m]
    rw [AdjoinRoot.mk_C]
    change _ = y p ^ 3 * δ p (F p (algebraMap R (A p) q))
    rw [AlgHom.commutes, gaussianFieldDerivative_polynomial]
  have hX : ∃ a : A p, F p a = y p ^ 3 * δ p (F p (m X)) := by
    refine ⟨algebraMap R (A p) (C (4 : ℂ)⁻¹ *
      (coverBranchPolynomial .gaussian p).derivative), ?_⟩
    dsimp only [m]
    rw [AdjoinRoot.mk_X, gaussianAffineRoot_toField, gaussianFieldDerivative_pow_clear,
      AlgHom.commutes]
  have add_closed {u v : A p} (hu : ∃ a, F p a = y p ^ 3 * δ p (F p u))
      (hv : ∃ a, F p a = y p ^ 3 * δ p (F p v)) :
      ∃ a, F p a = y p ^ 3 * δ p (F p (u+v)) := by
    obtain ⟨a, ha⟩ := hu
    obtain ⟨b, hb⟩ := hv
    exact ⟨a+b, by rw [map_add, ha, hb, map_add, map_add, mul_add]⟩
  have mul_closed {u v : A p} (hu : ∃ a, F p a = y p ^ 3 * δ p (F p u))
      (hv : ∃ a, F p a = y p ^ 3 * δ p (F p v)) :
      ∃ a, F p a = y p ^ 3 * δ p (F p (u*v)) := by
    obtain ⟨a, ha⟩ := hu
    obtain ⟨b, hb⟩ := hv
    refine ⟨u*b+v*a, ?_⟩
    rw [map_add, map_mul, map_mul, ha, hb, map_mul, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  have hpow (n : ℕ) : ∃ a : A p, F p a = y p ^ 3 * δ p (F p (m X ^ n)) := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      rw [pow_succ]
      exact @mul_closed (m X ^ n) (m X) ih hX
  refine AdjoinRoot.induction_on (gaussianAffinePolynomial p)
    (C := fun x => ∃ a, F p a = y p ^ 3 * δ p (F p x)) x ?_
  intro q
  change ∃ a, F p a = y p ^ 3 * δ p (F p (m q))
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    rw [map_add m]
    exact @add_closed (m q₁) (m q₂) h₁ h₂
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul m, map_pow m]
    exact @mul_closed (m (C a)) (m X ^ n) (hC a) (hpow n)

/-- Multiplication by the cube of the root clears every meromorphic
coordinate of an actual regular differential on the finite Gaussian chart. -/
theorem gaussianFiniteDifferential_cubeCleared (ω : Ω[A p⁄ℂ]) :
    ∃ a : A p, F p a = y p ^ 3 * e p (kaehlerChartPullback ((F p).restrictScalars ℂ) ω) := by
  let ϕ := (F p).restrictScalars ℂ
  have h : ω ∈ Submodule.span (A p) (Set.range (KaehlerDifferential.D ℂ (A p))) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  change ∃ a, F p a = y p ^ 3 * e p (kaehlerChartPullback ϕ ω)
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x, rfl⟩ := hu
    rw [kaehlerChartPullback_D]
    exact gaussianFiniteDerivative_cubeCleared p x
  | zero => exact ⟨0, by simp [kaehlerChartPullback]⟩
  | add u v hu hv ihU ihV =>
    obtain ⟨a, ha⟩ := ihU
    obtain ⟨b, hb⟩ := ihV
    have hAdd : kaehlerChartPullback ϕ (u+v) =
        kaehlerChartPullback ϕ u + kaehlerChartPullback ϕ v := by simp [kaehlerChartPullback]
    exact ⟨a+b, by rw [map_add, ha, hb, hAdd, map_add, mul_add]⟩
  | smul a u hu ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨a*b, ?_⟩
    rw [map_mul, hb, kaehlerChartPullback_smul, map_smul]
    change _ = y p ^ 3 * (F p a * _)
    ring

/-- For either primitive character, the normalized rational numerator
of a genuine regular affine Gaussian differential is polynomial. -/
theorem gaussianFiniteNormalizedDifferential_polynomial (hp : Function.Injective p)
    (k : Fin 4) (ω : Ω[A p⁄ℂ]) (f : K)
    (hw : kaehlerChartPullback ((F p).restrictScalars ℂ) ω =
      normalizedDifferential .gaussian p k f) :
    ∃ q : R, algebraMap R K q = f := by
  obtain ⟨a, ha⟩ := gaussianFiniteDifferential_cubeCleared p ω
  rw [hw, normalizedDifferential, map_smul, curveDifferentialCoordinate_dt, smul_eq_mul, mul_one] at ha
  let j : Fin 4 := ⟨3 - k.val, by omega⟩
  have hj : k.val + j.val = 3 := by dsimp only [j]; omega
  have hfac : F p a = algebraMap K (E p) f * y p ^ j.val := by
    rw [ha]
    calc
      y p ^ 3 * (algebraMap K (E p) f / y p ^ k.val) =
          (algebraMap K (E p) f * y p ^ j.val) * (y p ^ k.val / y p ^ k.val) := by
        rw [show y p ^ 3 = y p ^ k.val * y p ^ j.val by rw [← pow_add, hj]]
        ring
      _ = _ := by rw [div_self (pow_ne_zero _ (coveringCoordinate_ne_zero .gaussian p)), mul_one]
  have hm : (gaussianAffinePolynomial p).Monic := monic_X_pow_sub_C _ (by decide)
  let : Algebra.IsIntegral R (A p) := AdjoinRoot.isIntegral_of_monic hm
  have hi : IsIntegral R (F p a) := (Algebra.IsIntegral.isIntegral a).map (F p)
  have hY : y p ^ 4 = algebraMap K (E p) (algebraMap R K (coverBranchPolynomial .gaussian p)) :=
    coveringCoordinate_pow .gaussian p
  have hpower : (F p a)^4 = algebraMap K (E p)
      (f^4 * (algebraMap R K (coverBranchPolynomial .gaussian p))^j.val) := by
    rw [hfac, mul_pow, map_mul, map_pow, map_pow, ← pow_mul, Nat.mul_comm,
      pow_mul, hY]
  exact gaussian_polynomial_of_integral_power p hp j f
    ((isIntegral_algHom_iff (IsScalarTower.toAlgHom R K (E p))
      (algebraMap K (E p)).injective).mp (hpower ▸ hi.pow 4))

/-- The actual inverse character on the finite Gaussian chart has a
polynomial numerator in the meromorphic basis (dt/y). -/
theorem gaussianFiniteInverseEigenDifferential_polynomial (hp : Function.Injective p)
    (ζ : K) (hζ : IsPrimitiveRoot ζ 4) (ω : Ω[A p⁄ℂ])
    (hω : let w := kaehlerChartPullback ((F p).restrictScalars ℂ) ω
      deckDifferential .gaussian p ζ hζ.pow_eq_one w =
        (algebraMap K (E p) (ζ ^ 3)) • w) :
    ∃ q : R, kaehlerChartPullback ((F p).restrictScalars ℂ) ω =
      normalizedDifferential .gaussian p 1 (algebraMap R K q) := by
  obtain ⟨f, hf, -⟩ := normalizedDifferential_of_deck_eigen .gaussian p ζ hζ
    1 (by decide) (by decide) _ hω
  obtain ⟨q, hq⟩ := gaussianFiniteNormalizedDifferential_polynomial p hp (1 : Fin 4) ω f hf
  exact ⟨q, hq.symm ▸ hf⟩

#print axioms gaussianFiniteDifferential_cubeCleared
#print axioms gaussianFiniteNormalizedDifferential_polynomial
#print axioms gaussianFiniteInverseEigenDifferential_polynomial

end

end MumfordUpstream.CyclicPeriodCompactCurve
