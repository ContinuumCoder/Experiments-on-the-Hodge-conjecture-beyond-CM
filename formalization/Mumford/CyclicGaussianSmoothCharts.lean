import Mumford.CyclicPeriodField
import Mumford.DoubleSolidScheme

/-! Smooth Gaussian cyclic-curve equations in the finite and reciprocal charts. -/

namespace Mumford.CyclicGaussianSmoothCharts

open MvPolynomial Mumford.Cubic Mumford.CyclicPeriodField

noncomputable section

private def linearFactor {ι : Type*} (a c : ι → ℂ) (i : ι) : MvPolynomial Bool ℂ :=
  C (a i) * X false + C (c i)

private def fourfoldEquation {ι : Type*} [Fintype ι] (a c : ι → ℂ) : MvPolynomial Bool ℂ :=
  X true ^ 4 - ∏ i, linearFactor a c i

private theorem pderiv_true_product {ι : Type*} [DecidableEq ι] (a c : ι → ℂ) (s : Finset ι) :
    pderiv true (∏ i ∈ s, linearFactor a c i) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.prod_insert hi, pderiv_mul, ih]
      simp [linearFactor]

private theorem smooth_fourfoldEquation {ι : Type*} [Fintype ι] (a c : ι → ℂ)
    (hslope : ∀ i t, a i * t + c i = 0 → a i ≠ 0)
    (hsimple : ∀ i j t, a i * t + c i = 0 → a j * t + c j = 0 → i = j) :
    Algebra.Smooth ℂ (Mumford.DoubleSolid.HypersurfaceAlgebra (fourfoldEquation a c)) := by
  classical
  apply Mumford.DoubleSolid.hypersurfaceAlgebra_smooth
  intro x hx h
  have hy := h true
  rw [fourfoldEquation, map_sub, pderiv_true_product, sub_zero, pderiv_pow, pderiv_X_self] at hy
  have hproducts : (4 : ℂ) * x true ^ 3 = 0 := by simpa using hy
  have hx₁ : x true = 0 := by
    rcases mul_eq_zero.mp hproducts with h₄ | hy₀
    · norm_num at h₄
    · by_contra hn
      exact (pow_ne_zero 3 hn) hy₀
  have hx₀ : (∏ i, (a i * x false + c i)) = 0 := by
    unfold fourfoldEquation at hx
    have hp := hx
    rw [map_sub, map_pow, eval_X, hx₁] at hp
    change (0 : ℂ)^4 - eval x (∏ i, linearFactor a c i) = 0 at hp
    simp only [zero_pow (by decide : (4 : ℕ) ≠ 0), zero_sub, neg_eq_zero] at hp
    simpa [map_prod, linearFactor] using hp
  obtain ⟨i, hi⟩ := Finset.prod_eq_zero_iff.mp hx₀
  have hs : a i * x false + c i = 0 := hi.2
  let Q := ∏ j ∈ Finset.univ.erase i, linearFactor a c j
  have hQ : eval x Q ≠ 0 := by
    dsimp only [Q]
    rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj hzero
    have hz : a j * x false + c j = 0 := by simpa [linearFactor] using hzero
    exact (Finset.ne_of_mem_erase hj) (hsimple j i (x false) hz hs)
  have hep : eval x (linearFactor a c i) = 0 := by simpa [linearFactor] using hs
  have hdi : pderiv false (linearFactor a c i) = C (a i) := by
    simp [linearFactor]
  have hfactor : (∏ j, linearFactor a c j) = linearFactor a c i * Q :=
    (Finset.mul_prod_erase Finset.univ (linearFactor a c) (Finset.mem_univ i)).symm
  have hbase := h false
  rw [fourfoldEquation, map_sub, pderiv_pow, pderiv_X_of_ne (by decide : true ≠ false),
    mul_zero, hfactor, pderiv_mul, hdi] at hbase
  have hneq : a i * eval x Q ≠ 0 := mul_ne_zero (hslope i (x false) hs) hQ
  exact hneq (by simpa [hep] using hbase)

def gaussianFiniteEquation (p : IncidenceIndex → ℂ) : MvPolynomial Bool ℂ :=
  fourfoldEquation (fun _ => 1) (-p)

def gaussianInfinityEquation (p : IncidenceIndex → ℂ) : MvPolynomial Bool ℂ :=
  fourfoldEquation (-p) (fun _ => 1)

theorem gaussianFiniteEquation_eq (p : IncidenceIndex → ℂ) :
    gaussianFiniteEquation p = X true ^ 4 - ∏ i : IncidenceIndex, (X false - C (p i)) := by
  simp [gaussianFiniteEquation, fourfoldEquation, linearFactor, ← sub_eq_add_neg]

theorem gaussianFiniteEquation_eval (p : IncidenceIndex → ℂ) (x : Bool → ℂ) :
    eval x (gaussianFiniteEquation p) =
      x true ^ 4 - (coverBranchPolynomial .gaussian p).eval (x false) := by
  simp [gaussianFiniteEquation, fourfoldEquation, linearFactor, Fintype.prod_sum_type,
    IncidenceIndex, coverBranchPolynomial, CoverType.firstExponent,
    firstBranchPolynomial, lastBranchPolynomial, Polynomial.eval_prod, ← sub_eq_add_neg]

theorem gaussianInfinityEquation_eval (p : IncidenceIndex → ℂ) (x : Bool → ℂ) :
    eval x (gaussianInfinityEquation p) =
      x true ^ 4 - ∏ i : IncidenceIndex, (1 - p i * x false) := by
  simp [gaussianInfinityEquation, fourfoldEquation, linearFactor, sub_eq_add_neg, add_comm]

theorem gaussianFiniteEquation_smooth (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    Algebra.Smooth ℂ (Mumford.DoubleSolid.HypersurfaceAlgebra (gaussianFiniteEquation p)) := by
  apply smooth_fourfoldEquation
  · simp
  · intro i j t hi hj
    apply hp
    simp only [Pi.neg_apply, one_mul, ← sub_eq_add_neg, sub_eq_zero] at hi hj
    exact hi.symm.trans hj

theorem gaussianInfinityEquation_smooth (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    Algebra.Smooth ℂ (Mumford.DoubleSolid.HypersurfaceAlgebra (gaussianInfinityEquation p)) := by
  apply smooth_fourfoldEquation
  · intro i t hi hzero
    simp [hzero] at hi
  · intro i j t hi hj
    have ht : t ≠ 0 := by
      intro hzero
      simp [hzero] at hi
    apply hp
    apply mul_right_cancel₀ ht
    simp only [Pi.neg_apply] at hi hj
    linear_combination hj - hi

#print axioms gaussianFiniteEquation_eval
#print axioms gaussianInfinityEquation_eval
#print axioms gaussianFiniteEquation_smooth
#print axioms gaussianInfinityEquation_smooth

end

end Mumford.CyclicGaussianSmoothCharts
