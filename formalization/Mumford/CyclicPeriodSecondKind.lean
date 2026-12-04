import Mumford.CyclicPeriodParameterVelocity
import Mumford.CyclicPeriodInfinityOrders

/-! The varying eigendifferential is of the second kind: its chart
coefficients have vanishing residue at every possible pole. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The finite branch coefficient of the actual period variation has
at most a double pole, and the coefficient of `s⁻¹` vanishes. The unit
is expressed as an analytic function of the base coordinate, as in the
finite chart cover. -/
theorem branchVelocity_finite_residue_zero (b : CoverType) (p v : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (i : IncidenceIndex) (u : ℂ → ℂ) (hu : AnalyticAt ℂ u (p i))
    (hu₀ : u (p i) ≠ 0) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ HasDerivAt H 0 0 ∧
      H =ᶠ[𝓝[≠] (0:ℂ)] fun s => s^2 * finiteBranchDifferentialCoefficient
        (p i) (ramificationIndex b i) 1 (periodVelocityPolynomial b p v)
        (markedDivisorPolynomial p) (u ∘ branchParameter b p i) s := by
  let m := ramificationIndex b i
  let T := branchParameter b p i
  let V := periodVelocityPolynomial b p v
  let G := markedDivisorComplement p i
  have hm : 2 ≤ m := ramificationIndex_ge_two b i
  have hT : AnalyticAt ℂ T 0 := analyticAt_const.add (analyticAt_id.pow _)
  have hT₀ : T 0 = p i := by change p i+(0:ℂ)^m = p i; rw [zero_pow (by omega),add_zero]
  have hG₀ : G.eval (p i) ≠ 0 :=
    (markedDivisorDerivative_eval p i) ▸ markedDivisorDerivative_ne_zero p hp i
  let h (t : ℂ) := (m : ℂ) * V.eval t / (G.eval t * u t)
  have hh : AnalyticAt ℂ h (p i) := (analyticAt_const.mul (polynomial_eval_analyticAt V _)).div
    ((polynomial_eval_analyticAt G _).mul hu) (mul_ne_zero hG₀ hu₀)
  have hhT : AnalyticAt ℂ h (T 0) := hT₀.symm ▸ hh
  have hDeriv : HasDerivAt T 0 0 := by
    have hd := branchParameter_hasDerivAt b p i 0
    change HasDerivAt T ((m:ℂ)*(0:ℂ)^(m-1)) 0 at hd
    simpa [zero_pow (show m-1 ≠ 0 by omega)] using hd
  refine ⟨h ∘ T,hhT.comp hT,?_,?_⟩
  · simpa only [mul_zero] using hhT.differentiableAt.hasDerivAt.comp 0 hDeriv
  · have hS : ∀ᶠ s in 𝓝[≠] (0:ℂ), s ≠ 0 := self_mem_nhdsWithin
    have hNear (f : ℂ → ℂ) (hf : ContinuousAt f (T 0)) (hf₀ : f (T 0) ≠ 0) :
        ∀ᶠ s in 𝓝[≠] (0:ℂ), f (T s) ≠ 0 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        ((hf.comp hT.continuousAt).preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hf₀))
    have hUG := hNear (fun t => G.eval t) (polynomial_eval_analyticAt G (T 0)).continuousAt
      (by rwa [hT₀])
    have hUU := hNear u (by rw [hT₀]; exact hu.continuousAt) (by rwa [hT₀])
    filter_upwards [hS,hUG,hUU] with s hs hGs hus
    change (m:ℂ)* V.eval (T s) / (G.eval (T s)*u (T s)) =
      s^2 * (V.eval (T s) * ((m:ℂ)*s^(m-1)) /
        ((markedDivisorPolynomial p).eval (T s)*(s*u (T s))^1))
    have hZ : T s - p i = s^m := by change p i+s^m-p i = _; ring
    rw [markedDivisorPolynomial_factor p i,eval_mul,eval_sub,eval_X,eval_C,hZ,pow_one]
    change (m:ℂ)* V.eval (T s) / (G.eval (T s)*u (T s)) =
      s^2 * (V.eval (T s) * ((m:ℂ)*s^(m-1)) /
        ((s^m*G.eval (T s))*(s*u (T s))))
    have hPow : s*s^(m-1) = s^m := by
      rw [←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ m)]
    field_simp [hs,hGs,hus]
    linear_combination (m:ℂ) * V.eval (T s) * hPow.symm

theorem branchVelocity_infinity_regular (b : CoverType) (p v : IncidenceIndex → ℂ)
    (u : ℂ → ℂ) (hu : AnalyticAt ℂ u 0) (hu₀ : u 0 ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ infinityDifferentialCoefficient 1
      (periodVelocityPolynomial b p v) (markedDivisorPolynomial p) u =ᶠ[𝓝[≠] 0] g := by
  by_cases h : periodVelocityPolynomial b p v = 0
  · refine ⟨0,analyticAt_const,Filter.Eventually.of_forall (fun s => ?_)⟩
    simp [infinityDifferentialCoefficient,h]
  refine (infinityDifferentialCoefficient_extends_iff 1 _ _ h (markedDivisorPolynomial_monic p).ne_zero _ hu hu₀).mpr ?_
  have hV := periodVelocityPolynomial_degree_le b p v
  rw [infinityDifferentialOrder,markedDivisorPolynomial_degree]
  omega

#print axioms branchVelocity_finite_residue_zero
#print axioms branchVelocity_infinity_regular

end

end Mumford.CyclicPeriodField
