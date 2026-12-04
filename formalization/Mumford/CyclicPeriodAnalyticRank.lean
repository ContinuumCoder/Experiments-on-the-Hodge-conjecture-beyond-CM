import Mumford.CyclicPeriodEntireNumerator
import Mumford.CyclicPeriodPrimitiveDegree
import Mumford.CyclicPeriodCoverLogDerivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Once the inverse-character primitive descends on the base, its
analytic derivative gives the same cleared equation in the function field. -/

namespace Mumford.CyclicPeriodField

open Filter Set Topology Polynomial Mumford.Cubic

noncomputable section

private theorem markedDivisor_eval_ne_zero_off_branches (p : IncidenceIndex → ℂ)
    (t : ℂ) (ht : t ∉ range p) : (markedDivisorPolynomial p).eval t ≠ 0 := by
  change (evalRingHom t) (markedDivisorPolynomial p) ≠ 0
  rw [markedDivisorPolynomial_eq_prod,map_prod]
  refine Finset.prod_ne_zero_iff.mpr (fun i _ => ?_)
  simpa only [coe_evalRingHom,eval_sub,eval_X,eval_C,sub_ne_zero] using fun h => ht ⟨i,h.symm⟩

/-- The local derivative of the numerator obtained by multiplying a
primitive by the actual covering coordinate. -/
theorem hasDerivAt_descendedPrimitiveNumerator (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (v : IncidenceIndex → ℂ) (c t : ℂ) (ht : t ∉ range p)
    {y U h : ℂ → ℂ} (hy : DifferentiableAt ℂ y t) (hy₀ : y t ≠ 0)
    (hCover : (fun s => y s ^ b.coverDegree) =ᶠ[𝓝 t] fun s => (coverBranchPolynomial b p).eval s)
    (hU : HasDerivAt U (((periodVelocityPolynomial b p v).eval t / (markedDivisorPolynomial p).eval t - c) / y t) t)
    (hNumerator : (fun s => y s * U s) =ᶠ[𝓝 t] h) :
    HasDerivAt h ((periodVelocityPolynomial b p v).eval t / (markedDivisorPolynomial p).eval t - c +
      ((periodLogDerivativePolynomial b p).eval t / (markedDivisorPolynomial p).eval t) * h t) t := by
  let D := (markedDivisorPolynomial p).eval t
  let L := (periodLogDerivativePolynomial b p).eval t
  let V := (periodVelocityPolynomial b p v).eval t
  let d := b.coverDegree
  have hD : D ≠ 0 := markedDivisor_eval_ne_zero_off_branches p t ht
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr b.coverDegree_ne_zero
  have hY : y t ^ d = (coverBranchPolynomial b p).eval t := hCover.self_of_nhds
  have hDiff := ((hy.hasDerivAt.pow d).congr_of_eventuallyEq hCover.symm).unique ((coverBranchPolynomial b p).hasDerivAt t)
  have hLog := congrArg (Polynomial.eval t) (coverBranchPolynomial_derivative_identity b p hp)
  simp only [eval_mul,eval_C] at hLog
  rw [← hY,← hDiff,show y t ^ d = y t ^ (d - 1) * y t by
    rw [← pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr b.coverDegree_ne_zero)]] at hLog
  have hDeriv : deriv y t = (L / D) * y t := by
    apply mul_left_cancel₀ (mul_ne_zero hd (pow_ne_zero (d - 1) hy₀))
    apply mul_right_cancel₀ hD
    calc
      _ = ((d : ℂ) * L) * (y t ^ (d - 1) * y t) := hLog
      _ = _ := by field_simp [hD]
  have hMul := (hy.hasDerivAt.mul hU).congr_of_eventuallyEq hNumerator.symm
  rw [hDeriv] at hMul
  change HasDerivAt h ((L / D) * y t * U t + y t * ((V / D - c) / y t)) t at hMul
  change HasDerivAt h (V / D - c + (L / D) * h t) t
  convert hMul using 1
  rw [← hNumerator.self_of_nhds]
  rw [mul_comm (y t) ((V / D - c) / y t),div_mul_cancel₀ _ hy₀]
  ring

/-- On the fixed-three slice an entire numerator with the prescribed
order at infinity forces both velocity and scale correction to vanish. -/
theorem analyticPrimitive_fixed_slice_and_scale_zero (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (v : IncidenceIndex → ℂ) (c : ℂ) {h g : ℂ → ℂ}
    (hh : Differentiable ℂ h) (hg : AnalyticAt ℂ g 0)
    (hInfinity : ∀ᶠ s in 𝓝[≠] (0 : ℂ), g s = s ^ 2 * h s⁻¹)
    (hDerivative : ∀ t ∉ range p, HasDerivAt h
      ((periodVelocityPolynomial b p v).eval t / (markedDivisorPolynomial p).eval t - c +
        ((periodLogDerivativePolynomial b p).eval t / (markedDivisorPolynomial p).eval t) * h t) t)
    (hFix : ∀ j : Fin 3, v (fixedBranchIndex j) = 0) : v = 0 ∧ c = 0 := by
  obtain ⟨a₀,a₁,a₂,ha⟩ := quadratic_of_reciprocal_regular hh hg hInfinity
  let N : ℂ[X] := C a₀ * X ^ 2 + C a₁ * X + C a₂
  let D := markedDivisorPolynomial p
  let L := periodLogDerivativePolynomial b p
  let V := periodVelocityPolynomial b p v
  have hN : h = fun t => N.eval t := funext (fun t => (ha t).trans (by simp [N]))
  have hEquation : N.derivative * D - L * N = V - C c * D := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply ((finite_range p).infinite_compl : ((range p)ᶜ : Set ℂ).Infinite).mono
    intro t ht
    have hD : D.eval t ≠ 0 := markedDivisor_eval_ne_zero_off_branches p t ht
    have h := hDerivative t ht
    rw [hN] at h
    have hd : N.derivative.eval t = V.eval t / D.eval t - c + (L.eval t / D.eval t) * N.eval t :=
      (N.hasDerivAt t).unique h
    change (N.derivative * D - L * N).eval t = (V - C c * D).eval t
    simp only [eval_sub,eval_mul,eval_C]
    field_simp [hD] at hd
    linear_combination hd
  have hC : IsCoprime N 1 := ⟨0,1,by simp⟩
  have hCleared : clearedPeriodEquation b p v c N 1 := by
    simpa [clearedPeriodEquation,D,L,V] using hEquation
  have hv := clearedPeriodEquation_velocity_fixed_slice_zero b p hp v c N 1 monic_one hC hCleared hFix
  have hV : V = 0 := by simp [V,hv,periodVelocityPolynomial]
  have hNroot (i : IncidenceIndex) : N.eval (p i) = 0 := by
    have hD : D.eval (p i) = 0 := by
      change (markedDivisorPolynomial p).eval (p i) = 0
      rw [markedDivisorPolynomial_factor p i]
      simp
    have hL : L.eval (p i) ≠ 0 := by
      change (periodLogDerivativePolynomial b p).eval (p i) ≠ 0
      rw [periodLogDerivativePolynomial_eval_marked]
      exact mul_ne_zero (periodWeight_ne_zero b i)
        ((markedDivisorDerivative_eval p i) ▸ markedDivisorDerivative_ne_zero p hp i)
    have h := congrArg (Polynomial.eval (p i)) hEquation
    rw [hV] at h
    simp only [eval_sub,eval_mul,eval_C,eval_neg,hD,mul_zero,zero_sub,neg_zero] at h
    exact (mul_eq_zero.mp (neg_eq_zero.mp h)).resolve_left hL
  have hDegree : N.natDegree ≤ 2 := by
    have h₂ : (C a₀ * (X : ℂ[X]) ^ 2).natDegree ≤ 2 := (natDegree_C_mul_le _ _).trans (by simp)
    have h₁ : (C a₁ * (X : ℂ[X])).natDegree ≤ 2 := (natDegree_C_mul_le _ _).trans (by simp)
    have h₀ : (C a₂).natDegree ≤ 2 := by simp
    have h₂₁ : (C a₀ * (X : ℂ[X]) ^ 2 + C a₁ * X).natDegree ≤ 2 := by
      simpa only [max_self] using natDegree_add_le_of_le h₂ h₁
    simpa only [N,max_self] using natDegree_add_le_of_le h₂₁ h₀
  have hNz : N = 0 := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ (hp.comp fixedBranchIndex_injective).injOn
    · exact lt_of_le_of_lt N.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hDegree : _)
    · exact lt_of_le_of_lt ((0 : ℂ[X]).degree_le_natDegree) (by norm_num)
    · intro j _
      simpa using hNroot (fixedBranchIndex j)
  refine ⟨hv,?_⟩
  rw [hNz,hV] at hEquation
  have h := congrArg Neg.neg hEquation
  simp only [derivative_zero,zero_mul,mul_zero,sub_zero,neg_zero,zero_sub,neg_neg] at h
  have hc : C c = 0 := (mul_eq_zero.mp h.symm).resolve_right (markedDivisorPolynomial_monic p).ne_zero
  exact C_eq_zero.mp hc

/-- The velocity component of the same analytic comparison. -/
theorem analyticPrimitive_fixed_slice_zero (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (v : IncidenceIndex → ℂ) (c : ℂ) {h g : ℂ → ℂ}
    (hh : Differentiable ℂ h) (hg : AnalyticAt ℂ g 0)
    (hInfinity : ∀ᶠ s in 𝓝[≠] (0 : ℂ), g s = s ^ 2 * h s⁻¹)
    (hDerivative : ∀ t ∉ range p, HasDerivAt h
      ((periodVelocityPolynomial b p v).eval t / (markedDivisorPolynomial p).eval t - c +
        ((periodLogDerivativePolynomial b p).eval t / (markedDivisorPolynomial p).eval t) * h t) t)
    (hFix : ∀ j : Fin 3, v (fixedBranchIndex j) = 0) : v = 0 :=
  (analyticPrimitive_fixed_slice_and_scale_zero b p hp v c hh hg hInfinity hDerivative hFix).1

#print axioms analyticPrimitive_fixed_slice_zero
#print axioms analyticPrimitive_fixed_slice_and_scale_zero
#print axioms hasDerivAt_descendedPrimitiveNumerator

end

end Mumford.CyclicPeriodField
