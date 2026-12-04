import Mumford.CyclicPeriodAnalyticRank
import Mumford.CyclicPeriodCompactPrimitive
import Mumford.CyclicPeriodRamifiedRemovable

/-! The fixed-three rank criterion using actual closed path periods of
the varying Gaussian and Eisenstein differentials. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology Set Metric

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem analyticVelocityCoefficient_differentiableOn (b : CoverType)
    (p v : IncidenceIndex → ℂ) (c : ℂ) :
    DifferentiableOn ℂ (analyticVelocityCoefficient b p v c) (Set.range p)ᶜ := by
  intro t ht
  have hD : (markedDivisorPolynomial p).eval t ≠ 0 := by
    change (evalRingHom t) (markedDivisorPolynomial p) ≠ 0
    rw [markedDivisorPolynomial_eq_prod,map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    simp only [map_sub,coe_evalRingHom,eval_X,eval_C,sub_ne_zero]
    exact fun h => ht ⟨i,h.symm⟩
  have hV := polynomial_eval_analyticAt (periodVelocityPolynomial b p v) t
  have hD' := polynomial_eval_analyticAt (markedDivisorPolynomial p) t
  exact ((hV.div hD' hD).sub analyticAt_const).differentiableAt.differentiableWithinAt

/-- If the variation of the first eigenform minus a constant multiple
of the eigenform has zero integrals on every closed unbranched chain,
both the normalized velocity and the constant multiple vanish. -/
theorem genuine_closed_path_periods_fixed_slice_and_scale_zero (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (v : IncidenceIndex → ℂ) (c : ℂ)
    (hZero : ∀ x : unbranchedCover b p, ∀ k : ℂ,
      CoverPeriodChain (analyticVelocityCoefficient b p v c) x x k → k = 0)
    (hFix : ∀ j : Fin 3, v (fixedBranchIndex j) = 0) : v = 0 ∧ c = 0 := by
  let q := analyticVelocityCoefficient b p v c
  have hQ : DifferentiableOn ℂ q (Set.range p)ᶜ := analyticVelocityCoefficient_differentiableOn b p v c
  obtain ⟨U,h,hh,hCharts,hLocal⟩ := exists_descended_geometric_primitive_numerator b p q hQ hZero
  have hD (t : ℂ) (ht : t ∉ Set.range p) : HasDerivAt h
      ((periodVelocityPolynomial b p v).eval t / (markedDivisorPolynomial p).eval t - c +
        ((periodLogDerivativePolynomial b p).eval t / (markedDivisorPolynomial p).eval t)*h t) t := by
    obtain ⟨y,G,hy,hy₀,he,hG,hhG⟩ := hLocal t ht
    exact hasDerivAt_descendedPrimitiveNumerator b p hp v c t ht hy.differentiableAt hy₀ he hG hhG
  have hHol : DifferentiableOn ℂ h (Set.range p)ᶜ := fun t ht => (hD t ht).differentiableAt.differentiableWithinAt
  have hLimits (i : IncidenceIndex) : ∃ L : ℂ, Tendsto h (𝓝[≠] (p i)) (𝓝 L) := by
    obtain ⟨A,hA,he⟩ := geometric_primitive_finite_pullback_extends b p hp v c U hCharts h hh i
    have hm : 0 < ramificationIndex b i := lt_of_lt_of_le (by decide) (ramificationIndex_ge_two b i)
    exact ⟨A 0,tendsto_of_eventually_eq_ramified_pullback hm (p i) A h hA.continuousAt he⟩
  obtain ⟨H,hH,hEq⟩ := exists_entire_extension_of_marked_limits p h hHol hLimits
  obtain ⟨g,hg,hInf⟩ := geometric_primitive_reciprocal_extends b p v c U hCharts h hh
  obtain ⟨u,hu,hu₀,hValid⟩ := exists_reciprocal_primitive_chart b p
  have hInf' : ∀ᶠ s in 𝓝[≠] (0:ℂ), g s = s^2 * H s⁻¹ := by
    filter_upwards [hInf,hValid] with s hs hv
    rw [hEq _ hv.1]
    exact hs
  have hD' (t : ℂ) (ht : t ∉ Set.range p) : HasDerivAt H
      ((periodVelocityPolynomial b p v).eval t / (markedDivisorPolynomial p).eval t - c +
        ((periodLogDerivativePolynomial b p).eval t / (markedDivisorPolynomial p).eval t)*H t) t := by
    have hEventually : H =ᶠ[𝓝 t] h := by
      filter_upwards [(Set.finite_range p).isClosed.isOpen_compl.mem_nhds ht] with z hz
      exact hEq z hz
    simpa only [hEq t ht] using (hD t ht).congr_of_eventuallyEq hEventually
  exact analyticPrimitive_fixed_slice_and_scale_zero b p hp v c hH hg hInf' hD' hFix

theorem genuine_closed_path_periods_fixed_slice_zero (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (v : IncidenceIndex → ℂ) (c : ℂ)
    (hZero : ∀ x : unbranchedCover b p, ∀ k : ℂ,
      CoverPeriodChain (analyticVelocityCoefficient b p v c) x x k → k = 0)
    (hFix : ∀ j : Fin 3, v (fixedBranchIndex j) = 0) : v = 0 :=
  (genuine_closed_path_periods_fixed_slice_and_scale_zero b p hp v c hZero hFix).1

#print axioms genuine_closed_path_periods_fixed_slice_and_scale_zero
#print axioms genuine_closed_path_periods_fixed_slice_zero

end

end Mumford.CyclicPeriodField
