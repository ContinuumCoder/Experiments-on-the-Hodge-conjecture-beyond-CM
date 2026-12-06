import Mumford.CubicLogBoundaryRegular
import Mathlib.Algebra.Regular.Pow

/-! A polynomial variable and a product of the other variables
are regular in either order on an étale coordinate chart. -/

namespace Mumford.Cubic

open MvPolynomial RingTheory.Sequence

noncomputable section
set_option maxHeartbeats 1100000

private theorem product_variables_dvd_of_mul_normal {K σ : Type*} [Field K]
    [DecidableEq σ] (i : σ) (E : Finset σ) (hi : i ∉ E) (p : MvPolynomial σ K) :
    (∏ j ∈ E, X j) ∣ X i * p → (∏ j ∈ E, X j) ∣ p := by
  induction E using Finset.induction_on generalizing p with
  | empty => simp
  | @insert j E hj ih =>
    have hji : j ≠ i := fun h => hi (h ▸ Finset.mem_insert_self j E)
    have hi' : i ∉ E := fun hh => hi (Finset.mem_insert_of_mem hh)
    simp only [Finset.prod_insert hj]
    rintro ⟨a,ha⟩
    have hDiv : (X j : MvPolynomial σ K) ∣ X i * p := ⟨(∏ k ∈ E, X k) * a,by
      rw [ha,mul_assoc]⟩
    have hP : (X j : MvPolynomial σ K) ∣ p := by
      rcases (MvPolynomial.dvd_X_mul_iff.mp hDiv) with h | h
      · exact h
      · exact (hji (MvPolynomial.X_dvd_X.mp h.1).symm).elim
    obtain ⟨b,rfl⟩ := hP
    have hB : X i * b = (∏ k ∈ E, X k) * a := by
      apply mul_left_cancel₀ (MvPolynomial.X_ne_zero j)
      exact (mul_left_comm (X j) (X i) b).trans (ha.trans (mul_assoc _ _ _))
    obtain ⟨c,hc⟩ := ih hi' b ⟨a,hB⟩
    exact ⟨c,by rw [hc,mul_assoc]⟩

private theorem normal_regular_mod_product {K σ : Type*} [Field K]
    (i : σ) (E : Finset σ) (hi : i ∉ E) :
    IsRegular (Ideal.Quotient.mk (Ideal.span ({∏ j ∈ E, X j} : Set (MvPolynomial σ K))) (X i)) := by
  classical
  let I : Ideal (MvPolynomial σ K) := Ideal.span {∏ j ∈ E, X j}
  let ρ := Ideal.Quotient.mk I
  have hL : IsLeftRegular (ρ (X i)) := by
    intro a b hab
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    change ρ (X i) * ρ a = ρ (X i) * ρ b at hab
    have hP : (∏ j ∈ E, X j) ∣ X i * (a-b) := by
      apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change ρ (X i * (a-b)) = 0
      rw [mul_sub,map_sub,map_mul,map_mul,hab,sub_self]
    have he : ρ (a-b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
      ((product_variables_dvd_of_mul_normal i E hi (a-b)) hP))
    rwa [map_sub,sub_eq_zero] at he
  exact ⟨hL,fun _ _ h => hL (by simpa only [mul_comm] using h)⟩

theorem flatPolynomial_normal_regular_mod_product {K σ A : Type*} [Field K] [CommRing A]
    [Algebra (MvPolynomial σ K) A] [Module.Flat (MvPolynomial σ K) A]
    (i : σ) (E : Finset σ) (hi : i ∉ E) :
    let φ := algebraMap (MvPolynomial σ K) A
    IsRegular (Ideal.Quotient.mk (Ideal.span {φ (∏ j ∈ E, X j)}) (φ (X i))) := by
  dsimp only
  exact flat_principal_regular_mod (∏ j ∈ E, X j) (X i)
    (IsRegular.prod fun _ _ => MvPolynomial.isRegular_X) (normal_regular_mod_product i E hi)

theorem flatPolynomial_product_regular_mod_normal {K σ A : Type*} [Field K] [CommRing A]
    [Algebra (MvPolynomial σ K) A] [Module.Flat (MvPolynomial σ K) A]
    (i : σ) (E : Finset σ) (hi : i ∉ E) :
    let φ := algebraMap (MvPolynomial σ K) A
    IsRegular (Ideal.Quotient.mk (Ideal.span {φ (X i)}) (φ (∏ j ∈ E, X j))) := by
  intro φ
  rw [map_prod,map_prod]
  apply IsRegular.prod
  intro j hj
  exact flatPolynomial_variables_regular_mod (fun h => hi (h ▸ hj))

theorem flatPolynomial_normal_regular {K σ A : Type*} [Field K] [CommRing A]
    [Algebra (MvPolynomial σ K) A] [Module.Flat (MvPolynomial σ K) A] (i : σ) :
    IsRegular (algebraMap (MvPolynomial σ K) A (X i)) := by
  let R := MvPolynomial σ K
  have h : IsWeaklyRegular R ([X i] : List R) := by
    rw [isWeaklyRegular_singleton_iff]
    exact MvPolynomial.isRegular_X.left
  have hA := h.of_flat (S := A)
  simp only [List.map_cons,List.map_nil,isWeaklyRegular_singleton_iff] at hA
  have hL : IsLeftRegular (algebraMap R A (X i)) := hA
  exact ⟨hL, fun _ _ h => hL (by simpa only [mul_comm] using h)⟩

theorem flatPolynomial_product_regular {K σ A : Type*} [Field K] [CommRing A]
    [Algebra (MvPolynomial σ K) A] [Module.Flat (MvPolynomial σ K) A] (E : Finset σ) :
    IsRegular (algebraMap (MvPolynomial σ K) A (∏ j ∈ E, X j)) := by
  rw [map_prod]
  exact IsRegular.prod fun j _ => flatPolynomial_normal_regular j

private theorem coordinateProduct_dvd_of_dvd_mul {K σ : Type*} [Field K] [DecidableEq σ]
    (E : Finset σ) (g : MvPolynomial σ K) (hg : ∀ j ∈ E, ¬ X j ∣ g) (p : MvPolynomial σ K) :
    (∏ j ∈ E, X j) ∣ g * p → (∏ j ∈ E, X j) ∣ p := by
  induction E using Finset.induction_on generalizing p with
  | empty => simp
  | @insert j E hj ih =>
    have hRest (k : σ) (hk : k ∈ E) := hg k (Finset.mem_insert_of_mem hk)
    simp only [Finset.prod_insert hj]
    rintro ⟨a,ha⟩
    have hDiv : (X j : MvPolynomial σ K) ∣ g * p := ⟨(∏ k ∈ E, X k) * a,by
      rw [ha,mul_assoc]⟩
    have hp : (X j : MvPolynomial σ K) ∣ p :=
      ((X_prime (i := j)).dvd_mul.mp hDiv).resolve_left (hg j (Finset.mem_insert_self _ _))
    obtain ⟨b,rfl⟩ := hp
    have hB : g * b = (∏ k ∈ E, X k) * a := by
      apply mul_left_cancel₀ (MvPolynomial.X_ne_zero j)
      exact (mul_left_comm (X j) g b).trans (ha.trans (mul_assoc _ _ _))
    obtain ⟨c,hc⟩ := ih hRest b ⟨a,hB⟩
    exact ⟨c,by rw [hc,mul_assoc]⟩

theorem polynomial_regular_mod_coordinateProduct {K σ : Type*} [Field K] (E : Finset σ)
    (g : MvPolynomial σ K) (hg : ∀ j ∈ E, ¬ X j ∣ g) :
    IsRegular (Ideal.Quotient.mk (Ideal.span ({∏ j ∈ E, X j} : Set (MvPolynomial σ K))) g) := by
  classical
  let I : Ideal (MvPolynomial σ K) := Ideal.span {∏ j ∈ E, X j}
  let ρ := Ideal.Quotient.mk I
  have hL : IsLeftRegular (ρ g) := by
    intro a b hab
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    change ρ g * ρ a = ρ g * ρ b at hab
    have hP : (∏ j ∈ E, X j) ∣ g * (a-b) := by
      apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change ρ (g * (a-b)) = 0
      rw [mul_sub,map_sub,map_mul,map_mul,hab,sub_self]
    have he : ρ (a-b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
      ((coordinateProduct_dvd_of_dvd_mul E g hg (a-b)) hP))
    rwa [map_sub,sub_eq_zero] at he
  exact ⟨hL,fun _ _ h => hL (by simpa only [mul_comm] using h)⟩

#print axioms flatPolynomial_normal_regular_mod_product
#print axioms flatPolynomial_product_regular_mod_normal
#print axioms flatPolynomial_normal_regular
#print axioms flatPolynomial_product_regular
#print axioms polynomial_regular_mod_coordinateProduct

end
end Mumford.Cubic
