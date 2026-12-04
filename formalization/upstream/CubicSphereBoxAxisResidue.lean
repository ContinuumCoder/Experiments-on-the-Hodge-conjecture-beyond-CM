import MumfordUpstream.CubicFacetSpherePeriod
import MumfordUpstream.CubicSphereBoxScalarPeriod

/-! Cauchy's formulas in the two complex directions transverse to an
axis contour on the cubic facet. -/

namespace MumfordUpstream.CubicFacetPoleResidues

open Complex Filter Metric Polynomial Set Topology

noncomputable section
set_option maxHeartbeats 2400000

private theorem axisRootAnalyticSlices (u : ℂ × ℂ → ℂ) {q : ℂ × ℂ}
    (h : AnalyticAt ℂ u q) :
    AnalyticAt ℂ (fun r : ℂ => u (r,q.2)) q.1 ∧
      AnalyticAt ℂ (fun v : ℂ => u (q.1,v)) q.2 := by
  refine ⟨?_,?_⟩
  · exact AnalyticAt.comp (g := u) (f := fun r : ℂ => (r,q.2)) h
      (analyticAt_id.prod analyticAt_const)
  · exact AnalyticAt.comp (g := u) (f := fun v : ℂ => (q.1,v)) h
      (analyticAt_const.prod analyticAt_id)

private theorem axisRoot_deriv (u : ℂ × ℂ → ℂ) (ψ : ℂ[X]) {R : ℝ} (hR : 0 < R)
    (hU : AnalyticOnNhd ℂ u (ball 0 R ×ˢ ball 0 R)) (z : ℂ) (hz : z ≠ 0)
    (h0 : u (0,0) = z)
    (hEq : ∀ p ∈ ball 0 R ×ˢ ball 0 R, (u p)^2 = z^2 + p.2 - ψ.eval p.1) :
    deriv (fun v : ℂ => u (0,v)) 0 = 1 / (2*z) := by
  let f (v : ℂ) := u (0,v)
  have h₀ : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have hF : HasDerivAt f (deriv f 0) 0 :=
    (axisRootAnalyticSlices u (hU (0,0) ⟨h₀,h₀⟩)).2.differentiableAt.hasDerivAt
  have hD : HasDerivAt (fun v : ℂ => z^2 + v - ψ.eval 0) 1 0 :=
    ((hasDerivAt_id (0 : ℂ)).const_add _).sub_const _
  have hE : (fun v => f v ^ 2) =ᶠ[𝓝 (0 : ℂ)] (fun v => z^2 + v - ψ.eval 0) := by
    filter_upwards [isOpen_ball.mem_nhds h₀] with v hv
    exact hEq (0,v) ⟨h₀,hv⟩
  have hId := (hF.pow 2).unique (hD.congr_of_eventuallyEq hE)
  change deriv f 0 = _
  apply (eq_div_iff (mul_ne_zero two_ne_zero hz)).mpr
  simpa [f,h0,mul_assoc,mul_left_comm,mul_comm] using hId

/-- After integrating the equation coordinate and the second axis, the
surviving numerator is the coefficient of the axis being traversed. -/
theorem axisSphere_transverse_residue (κ a b q z : ℂ) (hq : q ≠ 0)
    (hz : z ≠ 0) (u : ℂ × ℂ → ℂ) (ψ : ℂ[X]) {R : ℝ}
    (hU : AnalyticOnNhd ℂ u (ball 0 R ×ˢ ball 0 R)) (h0 : u (0,0) = z)
    (hEq : ∀ p ∈ ball 0 R ×ˢ ball 0 R, (u p)^2 = z^2 + p.2 - ψ.eval p.1)
    {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 < d) (hdρ : d ≤ ρ) (hρR : ρ < R) :
    (∮ v in C(0,ρ), (∮ r in C(0,d), (a*q+b*r) * u (r,v) / (κ*q*v^2*r))) =
      boxCircleSpeed^2 * (a / (κ*(2*z))) := by
  have hR := hρ.trans hρR
  have h₀ : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hB : closedBall (0 : ℂ) ρ ⊆ ball 0 R :=
    fun _ hx => mem_ball.mpr ((mem_closedBall.mp hx).trans_lt hρR)
  have hdB : closedBall (0 : ℂ) d ⊆ ball 0 R :=
    fun _ hx => mem_ball.mpr (((mem_closedBall.mp hx).trans hdρ).trans_lt hρR)
  have hrC (v : ℂ) (hv : v ∈ ball 0 R) :
      (∮ r in C(0,d), (a*q+b*r) * u (r,v) / (κ*q*v^2*r)) =
        (boxCircleSpeed * (a/κ)) * ((1/v^2) • u (0,v)) := by
    let F (r : ℂ) := (a*q+b*r) * u (r,v) / (κ*q*v^2)
    have hD : DifferentiableOn ℂ F (closedBall 0 d) := by
      intro r hr
      have hUr := (axisRootAnalyticSlices u (hU (r,v) ⟨hdB hr,hv⟩)).1
      exact (((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).mul
        hUr).differentiableAt.div_const _).differentiableWithinAt
    have hC := hD.circleIntegral_sub_inv_smul (mem_ball_self hd : (0 : ℂ) ∈ ball 0 d)
    have hF (r : ℂ) : (r - 0)⁻¹ • F r = (a*q+b*r) * u (r,v) / (κ*q*v^2*r) := by
      simp [F,smul_eq_mul,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
    simp_rw [hF] at hC
    rw [hC]
    simp [F,boxCircleSpeed,smul_eq_mul,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm,hq]
  have hD : DifferentiableOn ℂ (fun v : ℂ => u (0,v)) (closedBall 0 ρ) :=
    fun v hv => (axisRootAnalyticSlices u (hU (0,v) ⟨h₀,hB hv⟩)).2.differentiableAt.differentiableWithinAt
  have hC := hD.deriv_eq_smul_circleIntegral hρ
  rw [axisRoot_deriv u ψ hR hU z hz h0 hEq] at hC
  calc
    _ = ∮ v in C(0,ρ), (boxCircleSpeed * (a/κ)) * ((1/v^2) • u (0,v)) := by
      apply circleIntegral.integral_congr hρ.le
      intro v hv
      exact hrC v (hB (sphere_subset_closedBall hv))
    _ = (boxCircleSpeed * (a/κ)) * (boxCircleSpeed * (1/(2*z))) := by
      rw [circleIntegral.integral_const_mul]
      simpa [boxCircleSpeed,smul_eq_mul] using
        congrArg (fun w : ℂ => (boxCircleSpeed * (a/κ)) * w) hC
    _ = _ := by simp [pow_two,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]

#print axioms axisSphere_transverse_residue

end
end MumfordUpstream.CubicFacetPoleResidues
