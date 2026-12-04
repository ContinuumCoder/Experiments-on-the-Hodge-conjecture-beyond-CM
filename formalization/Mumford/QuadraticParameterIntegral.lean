import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.Algebra.Polynomial.FieldDivision

/-! The simple parameter zero in a double cover gives an Eisenstein
equation over the transverse coordinate ring. -/

namespace Mumford.DoubleSolid

open Polynomial
open scoped Polynomial

noncomputable section

theorem quadraticParameterPolynomial_irreducible {R : Type*} [CommRing R] [IsDomain R]
    (g : R[X]) (hg : g.coeff 0 ≠ 0) : Irreducible (X^2 - C ((X : R[X]) * g) : R[X][X]) := by
  let x : R[X] := X
  let r := x * g
  let I := Ideal.span {x}
  have hx : Prime x := prime_X
  have hI : I.IsPrime := (Ideal.span_singleton_prime hx.ne_zero).mpr hx
  let F : R[X][X] := X^2 - C r
  have hMonic : F.Monic := monic_X_pow_sub_C r (by decide)
  have hDeg : F.natDegree = 2 := by simp [F, natDegree_X_pow_sub_C]
  have hE : F.IsEisensteinAt I := by
    apply hMonic.isEisensteinAt_of_mem_of_notMem hI.ne_top
    · intro n hn
      rw [hDeg] at hn
      change (X ^ 2 - C r : R[X][X]).coeff n ∈ I
      rw [coeff_sub, coeff_X_pow, ite_eq_right (ne_of_lt hn), zero_sub]
      by_cases h : n = 0
      · subst n
        rw [coeff_C_zero]
        apply I.neg_mem
        rw [Ideal.mem_span_singleton]
        exact dvd_mul_right x g
      · rw [coeff_C_of_ne_zero h]
        simp
    · change (X ^ 2 - C r : R[X][X]).coeff 0 ∉ I ^ 2
      intro H
      have h0 : (X ^ 2 - C r : R[X][X]).coeff 0 = -r := by simp [coeff_X_pow]
      rw [h0] at H
      have hR : r ∈ I ^ 2 := by simpa only [neg_neg] using (I ^ 2).neg_mem H
      change x * g ∈ Ideal.span {x} ^ 2 at hR
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_two] at hR
      have hg' : x ∣ g := (mul_dvd_mul_iff_left hx.ne_zero).mp hR
      exact hg (X_dvd_iff.mp hg')
  exact hE.irreducible hI hMonic.isPrimitive (by rw [hDeg]; decide)

#print axioms quadraticParameterPolynomial_irreducible

end
end Mumford.DoubleSolid
