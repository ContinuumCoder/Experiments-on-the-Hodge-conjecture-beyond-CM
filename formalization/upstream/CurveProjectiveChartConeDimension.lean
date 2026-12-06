import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Homogeneous.LocalizationFlat
import OAI.NumberTheory.PiExponent.LocalAlgebra.AffineTranscendenceDimension

/-! The localization of a graded domain at a nonzero element of degree one
is a polynomial algebra over its degree-zero chart with the variable inverted. -/

namespace MumfordUpstream.CurveProjectiveHilbertFamilies

open HomogeneousLocalization
open OAI.AlgebraicGeometry.HilbertScheme.Presentations.Homogeneous.LocalizationFlat.GradedHilbert

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {K R : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
  (G : ℕ → Submodule K R) [GradedAlgebra G] (s : R)

private abbrev A := HomogeneousLocalization.Away G s
private abbrev L := Localization.Away s
private abbrev t := algebraMap R (L s) s

private def chartPolynomialEvaluation : Polynomial (A G s) →+* L s :=
  Polynomial.eval₂RingHom (algebraMap (A G s) (L s)) (t s)

private theorem degreeFraction_clear (hs : s ∈ G 1) (d : ℕ) (a : G d) :
    algebraMap (A G s) (L s) (degreeFraction hs d a) * (t s) ^ d =
      algebraMap R (L s) a.val := by
  rw [HomogeneousLocalization.algebraMap_apply, val_degreeFraction, mul_assoc, ← mul_pow]
  rw [mul_comm (IsLocalization.Away.invSelf s), IsLocalization.Away.mul_invSelf, one_pow, mul_one]

private theorem exists_degreeFraction (hs : s ∈ G 1) (a : A G s) :
    ∃ (d : ℕ) (b : G d), degreeFraction hs d b = a := by
  obtain ⟨d, b, hb, h⟩ := HomogeneousLocalization.Away.mk_surjective G hs a
  exact ⟨d, ⟨b, by simpa only [smul_eq_mul, mul_one] using hb⟩, h⟩

private theorem map_chartPolynomialEvaluation_injective (hs : s ∈ G 1) (hn : s ≠ 0) :
    Function.Injective (chartPolynomialEvaluation G s) := by
  classical
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  apply le_antisymm _ bot_le
  intro p hp
  change chartPolynomialEvaluation G s p = 0 at hp
  apply Ideal.mem_bot.mpr
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_zero]
  by_cases hmem : n ∈ p.support
  · choose d a ha using fun j : ℕ => exists_degreeFraction G s hs (p.coeff j)
    let D := p.support.sup d
    let b (j : ℕ) : R := (a j).val * s ^ (D - d j) * s ^ j
    have hinj : Function.Injective (algebraMap R (L s)) :=
      IsLocalization.injective (L s) (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hn))
    have hClear (j : ℕ) (hj : j ∈ p.support) :
        (algebraMap (A G s) (L s) (p.coeff j) * (t s) ^ j) * (t s) ^ D =
          algebraMap R (L s) (b j) := by
      have hle : d j ≤ D := Finset.le_sup hj
      calc
        _ = ((algebraMap (A G s) (L s) (p.coeff j) * (t s) ^ d j) *
            (t s) ^ (D - d j)) * (t s) ^ j := by
          rw [mul_assoc _ ((t s) ^ d j), ← pow_add, Nat.add_sub_of_le hle, mul_right_comm]
        _ = _ := by
          rw [← ha j, degreeFraction_clear G s hs]
          simp only [b, map_mul, map_pow]
    have hsum : ∑ j ∈ p.support, b j = 0 := by
      apply hinj
      simp only [map_sum, map_zero]
      rw [← Finset.sum_congr rfl (fun j hj => hClear j hj), ← Finset.sum_mul]
      change p.eval₂ _ _ = 0 at hp
      rw [Polynomial.eval₂_eq_sum] at hp
      change (∑ j ∈ p.support, algebraMap (A G s) (L s) (p.coeff j) * (t s) ^ j) = 0 at hp
      rw [hp, zero_mul]
    have hgraded (j : ℕ) (hj : j ∈ p.support) : b j ∈ G (D + j) := by
      have hle : d j ≤ D := Finset.le_sup hj
      have hPow (m : ℕ) : s ^ m ∈ G m := by
        simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded m hs
      have hb := SetLike.mul_mem_graded (SetLike.mul_mem_graded (a j).property (hPow (D - d j))) (hPow j)
      rwa [Nat.add_sub_of_le hle] at hb
    have hcomp := congrArg (GradedAlgebra.proj G (D + n)) hsum
    rw [map_sum, map_zero, Finset.sum_eq_single n] at hcomp
    · rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same G (hgraded n hmem)] at hcomp
      have hz : a n = 0 := by
        apply Subtype.ext
        have h := (mul_eq_zero.mp hcomp).resolve_right (pow_ne_zero n hn)
        exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero (D - d n) hn)
      rw [← ha n, hz]
      exact map_zero (degreeFractionLinear hs (d n))
    · intro j hj hne
      rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne G (hgraded j hj)]
      omega
    · exact fun hn' => (hn' hmem).elim
  · exact Polynomial.notMem_support_iff.mp hmem

private theorem chartPolynomialEvaluation_range (hs : s ∈ G 1) (r : R) :
    ∃ p : Polynomial (A G s), chartPolynomialEvaluation G s p = algebraMap R (L s) r := by
  classical
  let a := DirectSum.decompose G r
  let p (d : ℕ) := Polynomial.C (degreeFraction hs d (a d)) * Polynomial.X ^ d
  have hp (d : ℕ) : chartPolynomialEvaluation G s (p d) = algebraMap R (L s) (a d).val := by
    simpa [chartPolynomialEvaluation, p] using degreeFraction_clear G s hs d (a d)
  refine ⟨∑ d ∈ a.support, p d, ?_⟩
  simp only [map_sum, hp]
  rw [← map_sum]
  exact congrArg (algebraMap R (L s)) (DirectSum.sum_support_decompose G r)

theorem gradedChart_trdeg_add_one_eq (hs : s ∈ G 1) (hn : s ≠ 0) :
    Algebra.trdeg K (A G s) + 1 = Algebra.trdeg K R := by
  letI : Algebra (Polynomial (A G s)) (L s) := (chartPolynomialEvaluation G s).toAlgebra
  have hInj := map_chartPolynomialEvaluation_injective G s hs hn
  letI : IsDomain (L s) := IsLocalization.isDomain_of_le_nonZeroDivisors _ (Submonoid.powers_le.mpr
    (mem_nonZeroDivisors_of_ne_zero hn))
  letI : IsDomain (A G s) := Function.Injective.isDomain (algebraMap (A G s) (L s))
    (HomogeneousLocalization.val_injective _)
  letI : IsScalarTower K (Polynomial (A G s)) (L s) := by
    apply IsScalarTower.of_algebraMap_eq
    intro r
    change algebraMap K (L s) r =
      Polynomial.eval₂ (algebraMap (A G s) (L s)) (t s) (Polynomial.C (algebraMap K (A G s) r))
    rw [Polynomial.eval₂_C, homogeneousLocalization_algebraMap, RingHom.comp_apply,
      HomogeneousLocalization.algebraMap_apply]
    change _ = Localization.mk ((algebraMap K (G 0) r).val) (1 : Submonoid.powers s)
    rw [Localization.mk_eq_mk', IsLocalization.mk'_one]
    exact IsScalarTower.algebraMap_apply K R (L s) r
  letI : FaithfulSMul (Polynomial (A G s)) (L s) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hInj
  letI : IsLocalization.Away (Polynomial.X : Polynomial (A G s)) (L s) := by
    refine IsLocalization.Away.mk _ (by simpa [RingHom.algebraMap_toAlgebra, chartPolynomialEvaluation] using
      (IsLocalization.Away.algebraMap_isUnit (S := L s) s)) (fun z => ?_) (fun p q hpq => ?_)
    · obtain ⟨n, r, h⟩ := IsLocalization.Away.surj s z
      obtain ⟨p, hp⟩ := chartPolynomialEvaluation_range G s hs r
      exact ⟨n, p, by simpa [RingHom.algebraMap_toAlgebra, chartPolynomialEvaluation] using h.trans hp.symm⟩
    · exact ⟨0, by simpa using hInj hpq⟩
  letI : FaithfulSMul R (L s) := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (IsLocalization.injective (L s) (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hn)))
  letI : Algebra.IsAlgebraic R (L s) := IsLocalization.isAlgebraic (L s) (Submonoid.powers s)
  letI : Algebra.IsAlgebraic (Polynomial (A G s)) (L s) :=
    IsLocalization.isAlgebraic (L s) (Submonoid.powers Polynomial.X)
  have hR := trdeg_add_eq K R (A := L s)
  have hP := trdeg_add_eq K (Polynomial (A G s)) (A := L s)
  simp only [trdeg_eq_zero, add_zero] at hR hP
  rw [hR, ← hP, ← trdeg_add_eq K (A G s) (A := Polynomial (A G s)), Polynomial.trdeg_of_isDomain]

#print axioms gradedChart_trdeg_add_one_eq

end
end MumfordUpstream.CurveProjectiveHilbertFamilies
