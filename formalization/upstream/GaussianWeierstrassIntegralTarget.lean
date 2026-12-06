import MumfordUpstream.GaussianWeierstrassScheme
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! The actual Weierstrass target is integral. The prime used for the
Eisenstein criterion is its coordinate `x`. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open Polynomial Mumford.Cubic
open scoped BigOperators

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev R := WeierstrassBase
private abbrev x : R := MvPolynomial.X 4
private abbrev s : R := MvPolynomial.X 3

variable (p : IncidenceIndex → ℂ)

private theorem incidence_ne_zero (z : ℂ) : incidence z ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (fun j : Fin 5 => if j = 2 then z ^ 3 + 1 else 0)) h
  simp [incidence] at he

private theorem incidenceProduct_ne_zero : incidenceProduct p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => incidence_ne_zero (p i)

private theorem s_sub_one_ne_zero : s - 1 ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (fun _ : Fin 5 => (0 : ℂ))) h
  simp [s] at he

private def coefficient : R := incidenceProduct p * (s ^ 3 * (s - 1) ^ 3)

private theorem coefficient_ne_zero : coefficient p ≠ 0 :=
  mul_ne_zero (incidenceProduct_ne_zero p)
    (mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero 3)) (pow_ne_zero _ s_sub_one_ne_zero))

private def specializeXZero : R →ₐ[ℂ] R :=
  MvPolynomial.aeval fun j : Fin 5 => if j = 4 then 0 else MvPolynomial.X j

private theorem specializeXZero_at_x : specializeXZero x = 0 := by
  simp [specializeXZero, x]

private theorem specializeXZero_coefficient : specializeXZero (coefficient p) = coefficient p := by
  have h (z : ℂ) : specializeXZero (incidence z) = incidence z := by
    simp [incidence, specializeXZero]
  have hs : specializeXZero s = s := by simp [specializeXZero, s]
  simp only [coefficient, incidenceProduct, map_mul, map_pow, map_sub, map_one, map_prod, h, hs]

private theorem x_not_dvd_coefficient : ¬ x ∣ coefficient p := by
  rintro ⟨z, hz⟩
  have h := congrArg specializeXZero hz
  rw [specializeXZero_coefficient, map_mul, specializeXZero_at_x, zero_mul] at h
  exact coefficient_ne_zero p h

private theorem equation_monic : (weierstrassEquation p).Monic :=
  monic_X_pow_sub_C _ (by decide)

private theorem equation_natDegree : (weierstrassEquation p).natDegree = 2 := by
  rw [weierstrassEquation,natDegree_X_pow_sub_C]

theorem weierstrassEquation_irreducible : Irreducible (weierstrassEquation p) := by
  let P : Ideal R := Ideal.span {x}
  have hp : Prime x := MvPolynomial.X_prime
  have hP : P.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have h := equation_monic p
  have hE : (weierstrassEquation p).IsEisensteinAt P := by
    apply h.isEisensteinAt_of_mem_of_notMem hP.ne_top
    · intro j hj
      rw [equation_natDegree] at hj
      change ((X ^ 2 - C (x ^ 3 + coefficient p * x)) : R[X]).coeff j ∈ P
      rw [coeff_sub, coeff_X_pow, ite_eq_right (ne_of_lt hj), zero_sub]
      by_cases he : j = 0
      · subst j
        rw [coeff_C_zero]
        apply P.neg_mem
        apply Ideal.mem_span_singleton.mpr
        exact dvd_add (dvd_pow_self x (by decide)) (dvd_mul_left _ _)
      · rw [coeff_C_of_ne_zero he]
        simp
    · change ((X ^ 2 - C (x ^ 3 + coefficient p * x)) : R[X]).coeff 0 ∉ P ^ 2
      intro hc
      have h₀ : ((X ^ 2 - C (x ^ 3 + coefficient p * x)) : R[X]).coeff 0 =
          -(x ^ 3 + coefficient p * x) := by
        rw [coeff_sub, coeff_X_pow, ite_eq_right (by decide : (0 : ℕ) ≠ 2), coeff_C_zero, zero_sub]
      rw [h₀] at hc
      have hd : x ^ 2 ∣ x ^ 3 + coefficient p * x := by
        apply Ideal.mem_span_singleton.mp
        rw [← Ideal.span_singleton_pow]
        simpa only [neg_neg] using (P ^ 2).neg_mem hc
      apply x_not_dvd_coefficient p
      have hr : x ∣ x ^ 2 + coefficient p := by
        apply (mul_dvd_mul_iff_left hp.ne_zero).mp
        convert hd using 1 <;> ring
      have hd₂ : x ∣ (x ^ 2 + coefficient p) - x ^ 2 := dvd_sub hr (dvd_pow_self x (by decide))
      simpa only [add_sub_cancel_left] using hd₂
  exact hE.irreducible hP h.isPrimitive (by rw [equation_natDegree]; decide)

set_option backward.isDefEq.respectTransparency true in
theorem rawWeierstrass_isDomain : IsDomain (WeierstrassRing p) := by
  let I : Ideal R[X] := Ideal.span {weierstrassEquation p}
  let : UniqueFactorizationMonoid R := MvPolynomial.uniqueFactorizationMonoid (Fin 5)
  let : UniqueFactorizationMonoid R[X] := Polynomial.uniqueFactorizationMonoid
  have h : Prime (weierstrassEquation p) := (weierstrassEquation_irreducible p).prime
  let : I.IsPrime := (Ideal.span_singleton_prime h.ne_zero).mpr h
  change IsDomain (R[X] ⧸ I)
  infer_instance

private theorem openDenominator_ne_zero : weierstrassDenominator p ≠ 0 := by
  let d := incidenceProduct p * (s * (s - 1)) * x
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero (incidenceProduct_ne_zero p)
    (mul_ne_zero (MvPolynomial.X_ne_zero 3) s_sub_one_ne_zero)) (MvPolynomial.X_ne_zero 4)
  intro h
  change AdjoinRoot.mk (weierstrassEquation p) (C d) = 0 at h
  have he := natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp h) (C_ne_zero.mpr hd)
  rw [equation_natDegree, natDegree_C] at he
  omega

instance weierstrassOpenRing_isDomain : IsDomain (WeierstrassOpenRing p) := by
  let : IsDomain (WeierstrassRing p) := rawWeierstrass_isDomain p
  exact IsLocalization.Away.isDomain (S := WeierstrassOpenRing p) (openDenominator_ne_zero p)

#print axioms weierstrassOpenRing_isDomain

end

end MumfordUpstream.GaussianWeierstrassScheme
