import MumfordUpstream.CyclicEisensteinRegularDifferential
import Mumford.CyclicPeriodExactDifferential

/-! Regular differentials in the primitive characters on the full finite
Eisenstein chart have the required polynomial numerators. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Algebra Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.CyclicEisensteinAffineNormalization
open Mumford.CyclicEisensteinIntegralCoefficients
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable (p : IncidenceIndex → ℂ)
variable [Fact (Irreducible (coverPolynomial .eisenstein p))]

private abbrev R := ℂ[X]
private abbrev K := RatFunc ℂ
private abbrev A := EisensteinAffineRing p
private abbrev E := CurveField .eisenstein p
private abbrev F := eisensteinAffineToField p
private abbrev T := algebraMap R (E p)
private abbrev τ := algebraMap K (E p)
private abbrev P := firstBranchPolynomial (K := ℂ) p
private abbrev Q := lastBranchPolynomial (K := ℂ) p
private abbrev y := coveringCoordinate .eisenstein p
private abbrev w := secondaryCoordinate p
private abbrev δ := curveFieldDerivative .eisenstein p
private abbrev e := curveDifferentialCoordinate .eisenstein p

private def differentialScale := w p * (y p)^2

private theorem eisensteinFieldDerivative_polynomial (q : R) :
    δ p (T p q) = T p q.derivative := by
  rw [IsScalarTower.algebraMap_apply R K (E p), curveFieldDerivative_algebraMap,
    ratFuncDerivative_polynomial, ← IsScalarTower.algebraMap_apply]

private theorem eisensteinClearedDerivative_auxiliary :
    (2 : E p) * w p * δ p (w p) = T p (Q p).derivative := by
  have h := congrArg (δ p) (secondaryCoordinate_sq p)
  change δ p ((w p)^2) = δ p (T p (Q p)) at h
  rw [Derivation.leibniz_pow, eisensteinFieldDerivative_polynomial] at h
  simpa only [Nat.reduceSub, pow_one, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
    mul_assoc] using h

private theorem eisensteinClearedDerivative_primary :
    (6 : E p) * differentialScale p * δ p (y p) =
      T p ((P p) * (Q p).derivative + 2 * (Q p) * (P p).derivative) := by
  have h := congrArg (δ p) (coveringCoordinate_cubed p)
  change δ p ((y p)^3) = δ p (T p (P p) * w p) at h
  rw [Derivation.leibniz_pow, Derivation.leibniz, eisensteinFieldDerivative_polynomial] at h
  have h3 : (3 : E p) * (y p)^2 * δ p (y p) =
      T p (P p) * δ p (w p) + w p * T p (P p).derivative := by
    simpa only [Nat.reduceSub, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, mul_assoc] using h
  calc
    _ = 2 * w p * ((3 : E p) * (y p)^2 * δ p (y p)) := by unfold differentialScale; ring
    _ = T p (P p) * (2 * w p * δ p (w p)) +
        2 * (w p)^2 * T p (P p).derivative := by rw [h3]; ring
    _ = _ := by
      rw [eisensteinClearedDerivative_auxiliary, secondaryCoordinate_sq]
      simp only [map_add, map_mul, map_ofNat]

private theorem algebraMap_inverse_numeral (n : ℂ) :
    T p (C n⁻¹) = (algebraMap ℂ (E p) n)⁻¹ := by
  change algebraMap R (E p) (algebraMap ℂ R n⁻¹) = _
  rw [← IsScalarTower.algebraMap_apply ℂ R (E p), map_inv₀]

private theorem field_two_ne_zero : (2 : E p) ≠ 0 := by
  have h := (algebraMap ℂ (E p)).injective.ne (show (2 : ℂ) ≠ 0 by norm_num)
  simpa only [map_ofNat, map_zero] using h

private theorem field_six_ne_zero : (6 : E p) ≠ 0 := by
  have h := (algebraMap ℂ (E p)).injective.ne (show (6 : ℂ) ≠ 0 by norm_num)
  simpa only [map_ofNat, map_zero] using h

private theorem eisensteinAffine_integral (hp : Function.Injective p) (x : A p) :
    IsIntegral R (F p x) := by
  rw [← eisensteinAffineIntegralClosureEquiv_apply_val p hp]
  exact (eisensteinAffineIntegralClosureEquiv p hp x).2

private theorem eisensteinClearedDerivative_integral (hp : Function.Injective p) {x : E p}
    (hx : IsIntegral R x) : IsIntegral R (differentialScale p * δ p x) := by
  let S : Set (E p) := {y p, w p}
  have hclosure : integralClosure R (E p) = Algebra.adjoin R S :=
    eisensteinAffineIntegralClosure_eq_adjoin p hp
  have h_int (z : E p) (hz : z ∈ Algebra.adjoin R S) : IsIntegral R z := by
    rw [← hclosure] at hz
    exact hz
  have hy : IsIntegral R (y p) := h_int _ (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hw : IsIntegral R (w p) := h_int _
    (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hscale : IsIntegral R (differentialScale p) := hw.mul (hy.pow 2)
  have hx' : x ∈ Algebra.adjoin R S := hclosure ▸ (show x ∈ integralClosure R (E p) from hx)
  clear hx
  induction hx' using Algebra.adjoin_induction with
  | mem z hz =>
    change z ∈ ({y p, w p} : Set (E p)) at hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · have h := eisensteinClearedDerivative_primary p
      have hm : differentialScale p * δ p (y p) =
          T p (C (6 : ℂ)⁻¹ * ((P p) * (Q p).derivative + 2 * (Q p) * (P p).derivative)) := by
        apply mul_left_cancel₀ (field_six_ne_zero p)
        rw [← mul_assoc, h, map_mul, algebraMap_inverse_numeral, map_ofNat,
          ← mul_assoc (6 : E p), mul_inv_cancel₀ (field_six_ne_zero p), one_mul]
      rw [hm]
      exact isIntegral_algebraMap
    · obtain rfl := Set.mem_singleton_iff.mp hz
      have hm : differentialScale p * δ p (w p) = T p (C (2 : ℂ)⁻¹ * (Q p).derivative) * (y p)^2 := by
        apply mul_left_cancel₀ (field_two_ne_zero p)
        calc
          _ = ((2 : E p) * w p * δ p (w p)) * (y p)^2 := by unfold differentialScale; ring
          _ = _ := by
            rw [eisensteinClearedDerivative_auxiliary, map_mul, algebraMap_inverse_numeral,
              map_ofNat, ← mul_assoc (2 : E p), ← mul_assoc (2 : E p),
              mul_inv_cancel₀ (field_two_ne_zero p), one_mul]
      rw [hm]
      exact isIntegral_algebraMap.mul (hy.pow 2)
  | algebraMap q =>
    rw [eisensteinFieldDerivative_polynomial]
    exact hscale.mul isIntegral_algebraMap
  | add u v hu hv ihU ihV =>
    rw [map_add, mul_add]
    exact ihU.add ihV
  | mul u v hu hv ihU ihV =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
    convert (h_int _ hu).mul ihV |>.add ((h_int _ hv).mul ihU) using 1
    ring

/-- Multiplication by `w*y²` gives an integral function for the coordinate
of every genuine regular differential on the finite Eisenstein chart. -/
theorem eisensteinFiniteDifferential_scaledIntegral (hp : Function.Injective p) (ω : Ω[A p⁄ℂ]) :
    IsIntegral R (differentialScale p * e p (kaehlerChartPullback ((F p).restrictScalars ℂ) ω)) := by
  let ϕ := (F p).restrictScalars ℂ
  have h : ω ∈ Submodule.span (A p) (Set.range (KaehlerDifferential.D ℂ (A p))) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  change IsIntegral R (differentialScale p * e p (kaehlerChartPullback ϕ ω))
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x, rfl⟩ := hu
    rw [kaehlerChartPullback_D]
    exact eisensteinClearedDerivative_integral p hp (eisensteinAffine_integral p hp x)
  | zero => simpa [kaehlerChartPullback] using (isIntegral_zero : IsIntegral R (0 : E p))
  | add u v hu hv ihU ihV =>
    have hAdd : kaehlerChartPullback ϕ (u+v) =
        kaehlerChartPullback ϕ u + kaehlerChartPullback ϕ v := by simp [kaehlerChartPullback]
    rw [hAdd, map_add, mul_add]
    exact ihU.add ihV
  | smul a u hu ih =>
    rw [kaehlerChartPullback_smul, map_smul, smul_eq_mul]
    change IsIntegral R (differentialScale p * (F p a * _))
    rw [mul_left_comm]
    exact (eisensteinAffine_integral p hp a).mul ih

private theorem firstBranchField_ne_zero : T p (P p) ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply R K (E p)]
  exact (map_ne_zero_iff _ (τ p).injective).mpr
    (RatFunc.algebraMap_ne_zero (firstBranchPolynomial_ne_zero p))

private theorem eisensteinScaledFirst (f : K) :
    differentialScale p * (τ p f / y p) =
      τ p (f / algebraMap R K (P p)) * (y p)^4 := by
  change (y p ^ 3 / T p (P p) * y p ^ 2) * (τ p f / y p) =
    τ p (f / algebraMap R K (P p)) * y p ^ 4
  rw [map_div₀, ← IsScalarTower.algebraMap_apply]
  field_simp [coveringCoordinate_ne_zero .eisenstein p, firstBranchField_ne_zero p]

private theorem eisensteinScaledOpposite (f : K) :
    differentialScale p * (τ p f / (y p)^5) = τ p (f / algebraMap R K (P p)) := by
  change (y p ^ 3 / T p (P p) * y p ^ 2) * (τ p f / y p ^ 5) =
    τ p (f / algebraMap R K (P p))
  rw [map_div₀, ← IsScalarTower.algebraMap_apply]
  field_simp [coveringCoordinate_ne_zero .eisenstein p, firstBranchField_ne_zero p]

/-- The inverse primitive character has a polynomial numerator in `dt/y`. -/
theorem eisensteinFiniteFirstNumerator_polynomial (hp : Function.Injective p)
    (ω : Ω[A p⁄ℂ]) (f : K)
    (hω : kaehlerChartPullback ((F p).restrictScalars ℂ) ω = normalizedDifferential .eisenstein p 1 f) :
    ∃ q : R, algebraMap R K q = f := by
  let c := f / algebraMap R K (P p)
  have hi := eisensteinFiniteDifferential_scaledIntegral p hp ω
  rw [hω, normalizedDifferential, map_smul, curveDifferentialCoordinate_dt, smul_eq_mul, mul_one,
    pow_one, eisensteinScaledFirst] at hi
  change IsIntegral R (τ p c * (y p)^4) at hi
  have hy : (y p)^6 = τ p (algebraMap R K (coverBranchPolynomial .eisenstein p)) :=
    coveringCoordinate_pow .eisenstein p
  have hpower : (τ p c * (y p)^4)^6 =
      τ p (c^6 * (algebraMap R K (coverBranchPolynomial .eisenstein p))^4) := by
    rw [mul_pow, map_mul, map_pow, map_pow, ← pow_mul, Nat.mul_comm, pow_mul, hy]
  have hnorm := (isIntegral_algHom_iff (IsScalarTower.toAlgHom R K (E p)) (τ p).injective).mp
    (hpower ▸ hi.pow 6)
  obtain ⟨q, hq⟩ := eisenstein_coefficient_of_integral_power p hp 4 c hnorm
  have hP : (algebraMap R K (P p)) ≠ 0 := RatFunc.algebraMap_ne_zero (firstBranchPolynomial_ne_zero p)
  refine ⟨q, hq.trans ?_⟩
  change f / algebraMap R K (P p) * algebraMap R K (P p) = f
  exact div_mul_cancel₀ _ hP

/-- The other primitive character requires exactly the product of all
four exponent-two branch factors in its polynomial numerator. -/
theorem eisensteinFiniteOppositeNumerator_polynomial (hp : Function.Injective p)
    (ω : Ω[A p⁄ℂ]) (f : K)
    (hω : kaehlerChartPullback ((F p).restrictScalars ℂ) ω = normalizedDifferential .eisenstein p 5 f) :
    ∃ q : R, algebraMap R K (q * P p) = f := by
  have hi := eisensteinFiniteDifferential_scaledIntegral p hp ω
  rw [hω, normalizedDifferential, map_smul, curveDifferentialCoordinate_dt, smul_eq_mul, mul_one,
    eisensteinScaledOpposite] at hi
  have hnorm := (isIntegral_algHom_iff (IsScalarTower.toAlgHom R K (E p)) (τ p).injective).mp hi
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hnorm
  refine ⟨q, ?_⟩
  rw [map_mul, hq, div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero (firstBranchPolynomial_ne_zero p))]

#print axioms eisensteinFiniteDifferential_scaledIntegral
#print axioms eisensteinFiniteFirstNumerator_polynomial
#print axioms eisensteinFiniteOppositeNumerator_polynomial

end
