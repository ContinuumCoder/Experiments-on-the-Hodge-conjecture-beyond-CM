import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Regular.Flat

/-! Distinct polynomial coordinates remain regular modulo each other
on any flat affine coordinate chart. -/

namespace Mumford.Cubic

open MvPolynomial RingTheory.Sequence
open scoped Pointwise

noncomputable section

private theorem isSMulRegular_quotSMulTop_iff {A : Type*} [CommRing A] (x y : A) :
    IsSMulRegular (QuotSMulTop x A) y ↔
      IsRegular (Ideal.Quotient.mk (Ideal.span ({x} : Set A)) y) := by
  let I := Ideal.span ({x} : Set A)
  have h : (x • (⊤ : Submodule A A)) = I := by
    rw [← Submodule.ideal_span_singleton_smul]
    change I • (⊤ : Ideal A) = I
    rw [Ideal.smul_eq_mul,← Ideal.one_eq_top,mul_one]
  let e : QuotSMulTop x A ≃ₗ[A] A ⧸ I := Submodule.quotEquivOfEq _ _ h
  refine (e.isSMulRegular_congr y).trans ?_
  change IsLeftRegular (Ideal.Quotient.mk I y) ↔ IsRegular (Ideal.Quotient.mk I y)
  constructor
  · intro hLeft
    exact ⟨hLeft,fun _ _ hEq => hLeft (by simpa only [mul_comm] using hEq)⟩
  · exact fun hReg => hReg.left

private theorem variables_regular_mod {K ι : Type*} [Field K] {i j : ι} (hij : j ≠ i) :
    IsRegular (Ideal.Quotient.mk (Ideal.span ({X i} : Set (MvPolynomial ι K))) (X j)) := by
  classical
  let I := Ideal.span ({X i} : Set (MvPolynomial ι K))
  let ρ := Ideal.Quotient.mk I
  have hLeft : IsLeftRegular (ρ (X j)) := by
    intro a b hab
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    change ρ (X j) * ρ a = ρ (X j) * ρ b at hab
    have hDvd : X i ∣ X j * (a-b) := by
      apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change ρ (X j * (a-b)) = 0
      rw [mul_sub,map_sub,map_mul,map_mul,hab,sub_self]
    have hDvd' : X i ∣ a-b := by
      rcases (MvPolynomial.dvd_X_mul_iff.mp hDvd) with h | h
      · exact h
      · exact (hij (MvPolynomial.X_dvd_X.mp h.1)).elim
    have he : ρ (a-b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hDvd')
    rw [map_sub,sub_eq_zero] at he
    exact he
  exact ⟨hLeft,fun _ _ h => hLeft (by simpa only [mul_comm] using h)⟩

theorem flatPolynomial_variables_regular_mod {K ι A : Type*} [Field K] [CommRing A]
    [Algebra (MvPolynomial ι K) A] [Module.Flat (MvPolynomial ι K) A] {i j : ι} (hij : j ≠ i) :
    IsRegular (Ideal.Quotient.mk (Ideal.span ({algebraMap (MvPolynomial ι K) A (X i)} : Set A))
      (algebraMap (MvPolynomial ι K) A (X j))) := by
  let R := MvPolynomial ι K
  have hR : IsWeaklyRegular R ([X i,X j] : List R) := by
    rw [isWeaklyRegular_cons_iff,isWeaklyRegular_singleton_iff]
    refine ⟨MvPolynomial.isRegular_X.left,?_⟩
    exact (isSMulRegular_quotSMulTop_iff _ _).mpr (variables_regular_mod hij)
  have hA := hR.of_flat (S := A)
  simp only [List.map_cons,List.map_nil,isWeaklyRegular_cons_iff] at hA
  exact (isSMulRegular_quotSMulTop_iff _ _).mp hA.2.1

theorem flat_principal_regular_mod {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B] (g t : A) (hg : IsRegular g)
    (ht : IsRegular (Ideal.Quotient.mk (Ideal.span ({g} : Set A)) t)) :
    IsRegular (Ideal.Quotient.mk (Ideal.span ({algebraMap A B g} : Set B)) (algebraMap A B t)) := by
  have h : IsWeaklyRegular A [g,t] := by
    rw [isWeaklyRegular_cons_iff,isWeaklyRegular_singleton_iff]
    exact ⟨hg.left,(isSMulRegular_quotSMulTop_iff _ _).mpr ht⟩
  have hB := h.of_flat (S := B)
  simp only [List.map_cons,List.map_nil,isWeaklyRegular_cons_iff] at hB
  exact (isSMulRegular_quotSMulTop_iff _ _).mp hB.2.1

#print axioms flatPolynomial_variables_regular_mod

end
end Mumford.Cubic
