import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-! The base-locus smoothness argument for the quartic pencil in the proof
of rational connectedness of the fixed-parameter fourfolds. -/

namespace Mumford.GaussianQuarticPencil

open Matrix Polynomial
open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K]

/-- The incidence hyperplane of an affine parameter in the symmetric cubic
coordinates. -/
def incidence (t : K) (x : Fin 4 → K) : K := ∑ j, t ^ j.val * x j

private theorem incidence_zero_of_four {t : Fin 4 → K} (ht : Function.Injective t)
    (x : Fin 4 → K) (hx : ∀ i, incidence (t i) x = 0) : x = 0 := by
  let A := Matrix.vandermonde t
  have hd : A.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (ht.ne (Finset.mem_Ioi.mp hj).ne')
  apply Matrix.mulVec_injective_of_det_ne_zero hd
  funext i
  simpa [A,incidence,Matrix.mulVec,Matrix.vandermonde_apply,dotProduct] using hx i

private theorem incidence_interpolation {t s : K} (h : t ≠ s) :
    ∃ v : Fin 4 → K, incidence t v = 1 ∧ incidence s v = 0 := by
  refine ⟨![-s / (t-s), (t-s)⁻¹, 0, 0], ?_, ?_⟩ <;>
    simp [incidence,Fin.sum_univ_four] <;> field_simp [sub_ne_zero.mpr h] <;> ring

variable (p q : Fin 4 → K)

/-- Directional derivative of the product of the four incidence equations. -/
def directional (p : Fin 4 → K) (x v : Fin 4 → K) : K :=
  ∑ i, incidence (p i) v * ∏ j ∈ Finset.univ.erase i, incidence (p j) x

def onLine (p : Fin 4 → K) (x v : Fin 4 → K) : Polynomial K :=
  ∏ i, (C (incidence (p i) x) + C (incidence (p i) v) * X)

theorem onLine_coeff_one (p : Fin 4 → K) (x v : Fin 4 → K) :
    (onLine p x v).coeff 1 = directional p x v := by
  have hc : (onLine p x v).derivative.eval 0 = (onLine p x v).coeff 1 := by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative]
    simp
  rw [← hc,onLine,directional,derivative_prod_finset]
  simp only [eval_finsetSum,eval_mul,eval_prod,derivative_add,derivative_C,derivative_mul,
    derivative_X,zero_mul,one_mul,zero_add,eval_C,eval_add,eval_X,add_zero,mul_comm]

/-- Euler's identity for the quartic product. -/
theorem directional_radial (p : Fin 4 → K) (x : Fin 4 → K) :
    directional p x x = 4 * ∏ i, incidence (p i) x := by
  unfold directional
  calc
    _ = ∑ _ : Fin 4, ∏ j, incidence (p j) x := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [mul_comm,Finset.prod_erase_mul _ _ hi]
    _ = _ := by simp [nsmul_eq_mul]

theorem directional_sub_radial (p : Fin 4 → K) (x v : Fin 4 → K) (a : K) :
    directional p x (v - a • x) = directional p x v - a * directional p x x := by
  have he (t : K) : incidence t (v - a • x) = incidence t v - a * incidence t x := by
    unfold incidence
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub]
    ring
  unfold directional
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [he]
  ring

private theorem directional_of_root (p : Fin 4 → K) (x v : Fin 4 → K)
    (i : Fin 4) (hi : incidence (p i) x = 0) :
    directional p x v = incidence (p i) v * ∏ j ∈ Finset.univ.erase i, incidence (p j) x := by
  apply Finset.sum_eq_single i
  · intro j _ hj
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm,Finset.mem_univ i⟩) hi,mul_zero]
  · intro h
    exact False.elim (h (Finset.mem_univ i))

private theorem no_two_in_both (h : Function.Injective (Sum.elim p q))
    (x : Fin 4 → K) (hx : x ≠ 0)
    {a a' b b' : Fin 4} (ha : a ≠ a') (hb : b ≠ b')
    (h₀ : incidence (p a) x = 0) (h₁ : incidence (p a') x = 0)
    (h₂ : incidence (q b) x = 0) (h₃ : incidence (q b') x = 0) : False := by
  have pairInj (c d : Fin 4) (hcd : c ≠ d) : Function.Injective ![c,d] := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hcd (show c = d from hij))
    · exact False.elim (hcd (show d = c from hij).symm)
    · rfl
  let z := Sum.map (![a,a'] : Fin 2 → Fin 4) (![b,b'] : Fin 2 → Fin 4)
  have hz : Function.Injective z := by
    rintro (i|i) (j|j) hij
    · exact congrArg Sum.inl (pairInj a a' ha (Sum.inl.inj hij))
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (pairInj b b' hb (Sum.inr.inj hij))
  let E : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  let t : Fin 4 → K := Sum.elim p q ∘ z ∘ E.symm
  have ht : Function.Injective t := h.comp (hz.comp E.symm.injective)
  apply hx (incidence_zero_of_four ht x ?_)
  intro i
  obtain ⟨j,rfl⟩ := E.surjective i
  change incidence (Sum.elim p q (z (E.symm (E j)))) x = 0
  rw [Equiv.symm_apply_apply]
  rcases j with j|j <;> fin_cases j
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

/-- At each point of the common base locus, the differential of every
quartic with both pencil coefficients nonzero is nonzero. -/
theorem quarticPencil_baseLocus_nonsingular (h : Function.Injective (Sum.elim p q))
    (x : Fin 4 → K) (hx : x ≠ 0) (u v : K) (hu : u ≠ 0) (hv : v ≠ 0)
    (hp : (∏ i, incidence (p i) x) = 0) (hq : (∏ i, incidence (q i) x) = 0) :
    ∃ w, (C u * onLine p x w + C v * onLine q x w).coeff 1 ≠ 0 := by
  classical
  obtain ⟨a,_,ha⟩ := Finset.prod_eq_zero_iff.mp hp
  obtain ⟨b,_,hb⟩ := Finset.prod_eq_zero_iff.mp hq
  have hab : p a ≠ q b := by
    intro hEq
    have he : (Sum.inl a : Fin 4 ⊕ Fin 4) = Sum.inr b := h hEq
    contradiction
  by_cases hA : ∀ j, j ≠ a → incidence (p j) x ≠ 0
  · obtain ⟨w,h₀,h₁⟩ := incidence_interpolation hab
    have hProduct : (∏ j ∈ Finset.univ.erase a, incidence (p j) x) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j hj => hA j (Finset.mem_erase.mp hj).1)
    refine ⟨w,?_⟩
    rw [coeff_add,coeff_C_mul,coeff_C_mul,onLine_coeff_one,onLine_coeff_one,
      directional_of_root p x w a ha,directional_of_root q x w b hb,h₀,h₁,one_mul,zero_mul,mul_zero,add_zero]
    exact mul_ne_zero hu hProduct
  · push Not at hA
    obtain ⟨a',haa',ha'⟩ := hA
    obtain ⟨w,h₁,h₀⟩ := incidence_interpolation hab.symm
    have hProduct : (∏ j ∈ Finset.univ.erase b, incidence (q j) x) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj hj₀
      exact no_two_in_both p q h x hx haa'.symm (Finset.mem_erase.mp hj).1.symm ha ha' hb hj₀
    refine ⟨w,?_⟩
    rw [coeff_add,coeff_C_mul,coeff_C_mul,onLine_coeff_one,onLine_coeff_one,
      directional_of_root p x w a ha,directional_of_root q x w b hb,h₀,h₁,one_mul,zero_mul,mul_zero,zero_add]
    exact mul_ne_zero hv hProduct

#print axioms quarticPencil_baseLocus_nonsingular
#print axioms directional_radial

end

end Mumford.GaussianQuarticPencil
