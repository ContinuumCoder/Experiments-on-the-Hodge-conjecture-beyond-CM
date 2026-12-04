import Mumford.CyclicPeriodCompactTransport

/-! Differentiation of the reciprocal covering coordinate throughout
the uniformly unbranched parameter chart. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology Set Metric

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

theorem unbranched_coverEvaluation_ne_zero (b : CoverType) (p : IncidenceIndex → ℂ) (t : ℂ)
    (ht : t ∉ Set.range p) : (coverBranchPolynomial b p).eval t ≠ 0 := by
  change (evalRingHom t) (coverBranchPolynomial b p) ≠ 0
  rw [coverBranchPolynomial,map_mul,map_pow,firstBranchPolynomial,lastBranchPolynomial,map_prod,map_prod]
  refine mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr ?_)) (Finset.prod_ne_zero_iff.mpr ?_)
  · intro i _
    simp only [map_sub,coe_evalRingHom,eval_X,eval_C,sub_ne_zero]
    exact fun e => ht ⟨.inl i,e.symm⟩
  · intro i _
    simp only [map_sub,coe_evalRingHom,eval_X,eval_C,sub_ne_zero]
    exact fun e => ht ⟨.inr i,e.symm⟩

theorem unbranched_at_parameter (b : CoverType) (p v : IncidenceIndex → ℂ)
    (ε t y : ℂ) (hy₀ : y ≠ 0) (hy : y^b.coverDegree =
      (coverBranchPolynomial b (fun i => p i+ε*v i)).eval t) :
    t ∉ Set.range (fun i => p i+ε*v i) := by
  rintro ⟨i,hi⟩
  change p i+ε*v i = t at hi
  have hEval : (coverBranchPolynomial b (fun i => p i+ε*v i)).eval t = 0 := by
    rw [coverBranchPolynomial_at_branch _ _ i,eval_mul,eval_pow,eval_sub,eval_X,eval_C,hi,sub_self]
    have hExp : branchExponent b i ≠ 0 := by cases b <;> cases i <;> simp [branchExponent,CoverType.firstExponent]
    rw [zero_pow hExp,zero_mul]
  exact pow_ne_zero _ hy₀ (hy.trans hEval)

/-- The branch equation and analytic unit fix the derivative at any
parameter in the chart, with no choice of logarithm in the formula. -/
theorem hasDerivAt_reciprocalCoveringCoordinate (b : CoverType) (p v : IncidenceIndex → ℂ)
    (δ : ℝ) (ε t : ℂ) (hε : ε ∈ Metric.ball (0:ℂ) δ) (Y : ℂ → ℂ)
    (hY : AnalyticAt ℂ Y ε) (hY₀ : Y ε ≠ 0)
    (hEq : ∀ z ∈ Metric.ball (0:ℂ) δ, (Y z)^b.coverDegree =
      (coverBranchPolynomial b (fun i => p i+z*v i)).eval t) :
    HasDerivAt (fun z => (Y z)⁻¹)
      ((∑ i : IncidenceIndex, periodWeight b i * v i / (t-(p i+ε*v i))) / Y ε) ε := by
  let P (i : IncidenceIndex) := p i+ε*v i
  have ht : t ∉ Set.range P := unbranched_at_parameter b p v ε t (Y ε) hY₀ (hEq ε hε)
  let u (z : ℂ) := Y (z+ε)
  have hu : AnalyticAt ℂ u 0 := by
    have hA : AnalyticAt ℂ (fun z : ℂ => z+ε) 0 := analyticAt_id.add analyticAt_const
    have hB : AnalyticAt ℂ Y ((fun z : ℂ => z+ε) 0) := by simpa using hY
    exact AnalyticAt.comp (f := fun z : ℂ => z+ε) hB hA
  have hE : (fun z => (u z)^b.coverDegree) =ᶠ[𝓝 (0:ℂ)]
      (fun z => (coverBranchPolynomial b (fun i => P i+z*v i)).eval t) := by
    have hT : ContinuousAt (fun z : ℂ => z+ε) 0 := continuousAt_id.add continuousAt_const
    have hN : ∀ᶠ z : ℂ in 𝓝 (0:ℂ), z+ε ∈ Metric.ball (0:ℂ) δ :=
      hT.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by simpa using hε))
    filter_upwards [hN] with z hz
    change Y (z+ε)^b.coverDegree = _
    rw [hEq _ hz]
    have h : (fun i => p i+(z+ε)*v i) = (fun i => P i+z*v i) := by
      funext i
      dsimp only [P]
      ring
    rw [h]
  have hu₀ : u 0 ≠ 0 := by simpa [u] using hY₀
  have hd := hasDerivAt_reciprocal_of_varying_cover b P v t ht u hu hu₀ hE
  rw [periodVelocityPolynomial_eval_divisor b P v t ht] at hd
  have hShift : HasDerivAt (fun z : ℂ => z-ε) 1 ε := (hasDerivAt_id ε).sub_const ε
  have hd' : HasDerivAt (fun z => (u z)⁻¹)
      ((∑ i : IncidenceIndex, periodWeight b i * v i / (t-P i)) / Y ε) ((fun z : ℂ => z-ε) ε) := by
    simpa [u] using hd
  have hc := HasDerivAt.comp (h := fun z : ℂ => z-ε) ε hd' hShift
  simpa [u,P,Function.comp_def] using hc

#print axioms hasDerivAt_reciprocalCoveringCoordinate

end

end Mumford.CyclicPeriodField
