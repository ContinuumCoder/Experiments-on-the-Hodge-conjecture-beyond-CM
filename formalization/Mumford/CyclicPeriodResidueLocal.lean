import Mumford.CyclicPeriodResidueCotangent
import Mumford.CyclicPeriodBranchCharts

/-! The weighted evaluation really is the simple-pole coefficient in a
complex coordinate at each marked point. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Multiplication by (t-p_i) removes the simple pole of the coefficient
of a quadratic differential, with the indicated value at (p_i). -/
theorem simplePoleCoefficient_at_markedPoint (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (F : ℂ[X]) (i : IncidenceIndex) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u (p i) ∧
      u (p i) = F.eval (p i) / (markedDivisorPolynomial p).derivative.eval (p i) ∧
      u =ᶠ[𝓝[≠] (p i)] fun t => (t - p i) * (F.eval t / (markedDivisorPolynomial p).eval t) := by
  let g := markedDivisorComplement p i
  have hG : g.eval (p i) ≠ 0 :=
    (markedDivisorDerivative_eval p i) ▸ markedDivisorDerivative_ne_zero p hp i
  let u (t : ℂ) := F.eval t / g.eval t
  refine ⟨u,(polynomial_eval_analyticAt F _).div (polynomial_eval_analyticAt g _) hG,?_,?_⟩
  · change F.eval (p i) / g.eval (p i) = _
    rw [markedDivisorDerivative_eval]
  · have hN : ∀ᶠ t in 𝓝[≠] (p i), t ≠ p i := self_mem_nhdsWithin
    have hU : ∀ᶠ t in 𝓝[≠] (p i), g.eval t ≠ 0 := by
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      exact (polynomial_eval_analyticAt g _).continuousAt.preimage_mem_nhds
        (isOpen_compl_singleton.mem_nhds hG)
    filter_upwards [hN,hU] with t hT hG
    change F.eval t / g.eval t = (t - p i) * (F.eval t / (markedDivisorPolynomial p).eval t)
    rw [markedDivisorPolynomial_factor p i,eval_mul,eval_sub,eval_X,eval_C]
    change F.eval t / g.eval t = (t - p i) * (F.eval t / ((t - p i) * g.eval t))
    field_simp [sub_ne_zero.mpr hT,hG]

#print axioms simplePoleCoefficient_at_markedPoint

end

end Mumford.CyclicPeriodField
