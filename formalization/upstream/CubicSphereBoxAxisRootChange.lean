import MumfordUpstream.CubicAxisLoopTransverseRoot

/-! A local holomorphic root of the facet equation represents a chosen
continuous branch, including when the axis contour changes its parameter. -/

namespace MumfordUpstream.CubicFacetPoleResidues

open Complex Filter Polynomial Set Topology

noncomputable section

theorem exists_analytic_sqrt_at_value {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℂ) (x : E) (w : ℂ) (hw : w ≠ 0) (hf : AnalyticAt ℂ f x)
    (hValue : w^2 = f x) :
    ∃ u : E → ℂ, AnalyticAt ℂ u x ∧ u x = w ∧ (fun y => u y ^ 2) =ᶠ[𝓝 x] f := by
  let b (y : E) := f y / w^2
  have hB : AnalyticAt ℂ b x := hf.div analyticAt_const (pow_ne_zero _ hw)
  have hOne : b x = 1 := by simp [b,← hValue,hw]
  have hLog : AnalyticAt ℂ Complex.log (b x) := by
    rw [hOne]
    exact analyticAt_clog (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)))
  let u (y : E) := w * Complex.exp ((1/2 : ℂ) * Complex.log (b y))
  have hU : AnalyticAt ℂ u x :=
    analyticAt_const.mul (analyticAt_cexp.comp (analyticAt_const.mul (hLog.comp hB)))
  refine ⟨u,hU,by simp [u,hOne],?_⟩
  have hN : ∀ᶠ y in 𝓝 x, b y ≠ 0 := by
    apply hB.continuousAt (isOpen_ne.mem_nhds ?_)
    simp [hOne]
  filter_upwards [hN] with y hy
  change (w * Complex.exp ((1/2 : ℂ) * Complex.log (b y)))^2 = f y
  rw [mul_pow,← Complex.exp_nat_mul]
  change w^2 * Complex.exp ((2 : ℂ)*(1/2 * Complex.log (b y))) = f y
  rw [show (2 : ℂ)*(1/2 * Complex.log (b y)) = Complex.log (b y) by ring,
    Complex.exp_log hy]
  unfold b
  exact mul_div_cancel₀ _ (pow_ne_zero _ hw)

theorem equal_near_of_squares_equal {E : Type*} [TopologicalSpace E]
    {x : E} {f g : E → ℂ} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hEq : f x = g x) (hNonzero : f x ≠ 0)
    (hSquares : (fun y => f y ^ 2) =ᶠ[𝓝 x] fun y => g y ^ 2) : f =ᶠ[𝓝 x] g := by
  have hNz : f x + g x ≠ 0 := by
    rw [← hEq,← two_mul]
    exact mul_ne_zero two_ne_zero hNonzero
  filter_upwards [(hf.add hg) (isOpen_ne.mem_nhds hNz),hSquares] with y hy hy'
  have hProd : (f y - g y) * (f y + g y) = 0 := by linear_combination hy'
  have hDiff : f y - g y = 0 := (mul_eq_zero.mp hProd).resolve_right hy
  exact sub_eq_zero.mp hDiff

#print axioms exists_analytic_sqrt_at_value
#print axioms equal_near_of_squares_equal

end
end MumfordUpstream.CubicFacetPoleResidues
