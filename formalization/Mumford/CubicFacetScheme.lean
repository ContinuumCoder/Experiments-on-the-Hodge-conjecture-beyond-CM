import Mumford.CubicExceptionalOrbitFaces
import Mathlib.Algebra.Polynomial.Laurent

/-! Algebraic elimination on the three facet slices of a cubic
Newton modification. -/

namespace Mumford.Cubic.Toric

open MvPolynomial
open scoped Polynomial

noncomputable section

private abbrev P := MvPolynomial (Fin 3) ℂ
private abbrev torusDenominator : P := X 0 * (X 1 * X 2)
private abbrev torusCoefficients := Localization.Away torusDenominator
private abbrev t (j : Fin 3) := algebraMap P torusCoefficients (X j)

private theorem torusDenominator_ne_zero : torusDenominator ≠ 0 :=
  mul_ne_zero (X_ne_zero _) (mul_ne_zero (X_ne_zero _) (X_ne_zero _))

local instance : IsDomain torusCoefficients :=
  IsLocalization.Away.isDomain (S := torusCoefficients) torusDenominator_ne_zero

private def sliceConstant (δ : ℂ) (f g : ℂ[X]) : P :=
  X 0 ^ 2 + C δ + f.eval₂ C (X 1) + g.eval₂ C (X 2)

private theorem sliceConstant_ne_zero (δ : ℂ) (f g : ℂ[X]) : sliceConstant δ f g ≠ 0 := by
  intro h
  have h₁ := congrArg (eval ![1, 1, 1]) h
  have h₂ := congrArg (eval ![2, 1, 1]) h
  rw [map_zero] at h₁ h₂
  have he (x : ℂ) :
      eval ![x, 1, 1] (sliceConstant δ f g) = x ^ 2 + δ + f.eval 1 + g.eval 1 := by
    have hcomp : (eval ![x, 1, 1]).comp (C : ℂ →+* P) = RingHom.id ℂ := by
      apply RingHom.ext
      intro z
      change eval ![x, 1, 1] (C z : P) = z
      simp
    simp [sliceConstant, Polynomial.hom_eval₂, hcomp]
  rw [he 1] at h₁
  rw [he 2] at h₂
  have hn : (3 : ℂ) = 0 := by linear_combination h₂ - h₁
  norm_num at hn

private theorem sliceCoefficient_isUnit (κ : ℂ) (hκ : κ ≠ 0) :
    IsUnit (algebraMap ℂ torusCoefficients κ * (t 1 * t 2)) := by
  have hk : IsUnit (algebraMap ℂ torusCoefficients κ) :=
    (isUnit_iff_ne_zero.mpr hκ).map (algebraMap ℂ torusCoefficients)
  have ht : IsUnit (t 1 * t 2) := by
    let r : torusCoefficients := t 0 * IsLocalization.Away.invSelf torusDenominator
    have hr : (t 1 * t 2) * r = 1 := by
      calc
        _ = algebraMap P torusCoefficients torusDenominator *
            IsLocalization.Away.invSelf torusDenominator := by unfold r; simp only [map_mul]; ring
        _ = 1 := IsLocalization.Away.mul_invSelf torusDenominator
    exact ⟨⟨_, r, hr, (mul_comm _ _).trans hr⟩, rfl⟩
  exact hk.mul ht

/-- In torus coordinates at t=1 the actual three facet equations
are linear in the remaining high-weight coordinate. -/
def facetTorusEquation (κ δ : ℂ) (f g : ℂ[X]) : torusCoefficients[X] :=
  Polynomial.C (algebraMap ℂ torusCoefficients κ * (t 1 * t 2)) * Polynomial.X +
    Polynomial.C (algebraMap P torusCoefficients (sliceConstant δ f g))

/-- Solving the high-weight coordinate gives a principal open in the
three-dimensional parameter torus. The localization element is nonzero. -/
theorem facetTorus_localized_equation (κ δ : ℂ) (hκ : κ ≠ 0) (f g : ℂ[X]) :
    let Q := torusCoefficients[X] ⧸ Ideal.span ({facetTorusEquation κ δ f g} : Set torusCoefficients[X])
    ∃ b : torusCoefficients, b ≠ 0 ∧ Nonempty
      (Localization.Away ((Ideal.Quotient.mk _ Polynomial.X) : Q) ≃+* Localization.Away b) := by
  intro Q
  let u := (sliceCoefficient_isUnit κ hκ).unit
  let v := algebraMap P torusCoefficients (sliceConstant δ f g)
  have hv : v ≠ 0 := (map_ne_zero_iff _
    (IsLocalization.injective torusCoefficients (powers_le_nonZeroDivisors_of_noZeroDivisors
      torusDenominator_ne_zero))).2 (sliceConstant_ne_zero δ f g)
  let b := -(↑u⁻¹ : torusCoefficients) * v
  have hb : b ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Units.ne_zero u⁻¹)) hv
  refine ⟨b, hb, ⟨?_⟩⟩
  exact unitLinearTorusRingEquiv u v

section Laurent

open LaurentPolynomial

variable {R : Type*} [CommRing R] [IsDomain R]

private def solveLaurent (c : R) : R[T;T⁻¹] →+* Localization.Away c :=
  LaurentPolynomial.eval₂ (algebraMap R _) (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away c) c).unit

private theorem solveLaurent_surjective (c : R) (hc : c ≠ 0) :
    Function.Surjective (solveLaurent c) := by
  let A := Localization.Away c
  let : IsDomain A := IsLocalization.Away.isDomain (S := A) hc
  let x : Aˣ := (IsLocalization.Away.algebraMap_isUnit (S := A) c).unit
  intro a
  obtain ⟨⟨b,es⟩,he⟩ := IsLocalization.surj (Submonoid.powers c) a
  obtain ⟨n, hn⟩ := es.property
  have h : a * (x : A) ^ n = algebraMap R A b := by
    change a * algebraMap R A es.val = _ at he
    rw [← hn, map_pow] at he
    exact he
  refine ⟨LaurentPolynomial.C b * T (-(n : ℤ)), ?_⟩
  change LaurentPolynomial.eval₂ (algebraMap R A) x _ = a
  rw [eval₂_C_mul_T_neg_n]
  apply mul_right_cancel₀ (pow_ne_zero n (Units.ne_zero x))
  rw [h, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]

private theorem solveLaurent_kernel (c : R) (hc : c ≠ 0) :
    RingHom.ker (solveLaurent c) =
      Ideal.span ({(Polynomial.X - Polynomial.C c).toLaurent} : Set R[T;T⁻¹]) := by
  let p : R[X] := Polynomial.X - Polynomial.C c
  have hp : solveLaurent c p.toLaurent = 0 := by
    simp [solveLaurent, p]
  apply le_antisymm
  · intro F hF
    have h0 : solveLaurent c F = 0 := hF
    obtain ⟨n,q,hq⟩ := LaurentPolynomial.exists_T_pow F
    have hq0 : solveLaurent c q.toLaurent = 0 := by rw [hq, map_mul, h0, zero_mul]
    have hqRoot : Polynomial.IsRoot q c := by
      apply (IsLocalization.injective (Localization.Away c)
        (powers_le_nonZeroDivisors_of_noZeroDivisors hc))
      simpa [solveLaurent, Polynomial.eval₂_at_apply] using hq0
    obtain ⟨u,hu⟩ := Polynomial.dvd_iff_isRoot.mpr hqRoot
    have hL : F = p.toLaurent * (u.toLaurent * T (-(n : ℤ))) := by
      calc
        F = F * T (n : ℤ) * T (-(n : ℤ)) := by rw [mul_T_assoc, add_neg_cancel, T_zero, mul_one]
        _ = q.toLaurent * T (-(n : ℤ)) := by rw [hq]
        _ = p.toLaurent * (u.toLaurent * T (-(n : ℤ))) := by rw [hu, map_mul, mul_assoc]
    exact Ideal.mem_span_singleton.mpr ⟨_,hL⟩
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp)

/-- The equation T=c on the Laurent torus gives the localization of
the coefficient ring at c. -/
def linearLaurentQuotientEquivAway (c : R) (hc : c ≠ 0) :
    (R[T;T⁻¹] ⧸ Ideal.span ({(Polynomial.X - Polynomial.C c).toLaurent} : Set R[T;T⁻¹])) ≃+*
      Localization.Away c :=
  (Ideal.quotEquivOfEq (solveLaurent_kernel c hc).symm).trans
    (RingHom.quotientKerEquivOfSurjective (f := solveLaurent c) (solveLaurent_surjective c hc))

end Laurent

#print axioms facetTorus_localized_equation
#print axioms linearLaurentQuotientEquivAway

end
end Mumford.Cubic.Toric
