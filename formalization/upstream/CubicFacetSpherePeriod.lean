import MumfordUpstream.CubicFacetSphereTube
import Mathlib.Analysis.Complex.CauchyIntegral

/-! The three complex contour integrals in the latitude coordinates of
the compact sphere tube. Cauchy's derivative formula integrates the
actual double pole in the equation coordinate. -/

namespace MumfordUpstream.CubicFacetPoleResidues

open Complex Filter Metric Polynomial Set Topology

noncomputable section
set_option maxHeartbeats 2400000

private theorem facetRoot_analytic_axis (u : ℂ × ℂ × ℂ → ℂ) {R : ℝ}
    (hu : AnalyticOnNhd ℂ u (facetRootDomain R)) {q r v : ℂ}
    (h : (q,r,v) ∈ facetRootDomain R) :
    AnalyticAt ℂ (fun x : ℂ => u (x,r,v)) q ∧
      AnalyticAt ℂ (fun x : ℂ => u (q,x,v)) r ∧
      AnalyticAt ℂ (fun x : ℂ => u (q,r,x)) v := by
  have hh := hu (q,r,v) h
  refine ⟨?_, ?_, ?_⟩
  · exact AnalyticAt.comp (g := u) (f := fun x : ℂ => (x,r,v)) hh
      (analyticAt_id.prod analyticAt_const)
  · exact AnalyticAt.comp (g := u) (f := fun x : ℂ => (q,x,v)) hh
      (analyticAt_const.prod (analyticAt_id.prod analyticAt_const))
  · exact AnalyticAt.comp (g := u) (f := fun x : ℂ => (q,r,x)) hh
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))

private theorem facetRoot_equationDerivative (δ : ℂ) (φ ψ : ℂ[X])
    (u : ℂ × ℂ × ℂ → ℂ) {R : ℝ} (hR : 0 < R)
    (hu : AnalyticOnNhd ℂ u (facetRootDomain R))
    (hE : ∀ x ∈ facetRootDomain R,
      (u x)^2 = x.2.2 - φ.eval x.1 - ψ.eval x.2.1 - δ ∧ u x ≠ 0)
    (q r : ℂ) (hq : q ∈ ball 0 R) (hr : r ∈ ball 0 R) :
    deriv (fun v : ℂ => u (q,r,v)) 0 = 1 / (2 * u (q,r,0)) := by
  let U (v : ℂ) := u (q,r,v)
  have h₀ : (q,r,(0 : ℂ)) ∈ facetRootDomain R := ⟨hq,hr,mem_ball_self hR⟩
  have hD : HasDerivAt U (deriv U 0) 0 :=
    (facetRoot_analytic_axis u hu h₀).2.2.differentiableAt.hasDerivAt
  have hP : HasDerivAt (fun v : ℂ => v - φ.eval q - ψ.eval r - δ) 1 0 :=
    (((hasDerivAt_id (0 : ℂ)).sub_const _).sub_const _).sub_const _
  have hEq : (fun v => U v ^ 2) =ᶠ[𝓝 0] (fun v => v - φ.eval q - ψ.eval r - δ) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR : (0 : ℂ) ∈ ball 0 R)] with v hv
    exact (hE (q,r,v) ⟨hq,hr,hv⟩).1
  have hId := (hD.pow 2).unique (hP.congr_of_eventuallyEq hEq)
  have hU : U 0 ≠ 0 := (hE _ h₀).2
  change deriv U 0 = _
  apply (eq_div_iff (mul_ne_zero two_ne_zero hU)).mpr
  simpa [mul_assoc, mul_left_comm, mul_comm] using hId

private def contourConstant : ℂ := 2 * (Real.pi : ℂ) * Complex.I

/-- Independently of the nonzero latitude radius, the nested contour
integral detects precisely the coefficient of the radial weight-one
coordinate. The other two linear numerator terms cancel by Cauchy's
formula in the two axis coordinates. -/
theorem facetSphere_latitude_period (κ δ a b c : ℂ) (φ ψ : ℂ[X])
    (hκ : κ ≠ 0) (u : ℂ × ℂ × ℂ → ℂ) {R : ℝ}
    (hu : AnalyticOnNhd ℂ u (facetRootDomain R))
    (hE : ∀ x ∈ facetRootDomain R,
      (u x)^2 = x.2.2 - φ.eval x.1 - ψ.eval x.2.1 - δ ∧ u x ≠ 0)
    {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 < d) (hdρ : d ≤ ρ) (hρR : ρ < R) :
    (∮ q in C(0,ρ), (∮ v in C(0,ρ), (∮ r in C(0,d),
       (a*q+b*r+c) * u (q,r,v) / (κ*q*v^2*r)))) =
       (2 * (Real.pi : ℂ) * Complex.I)^3 * (c / (κ * (2 * u (0,0,0)))) := by
  have hR := hρ.trans hρR
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hB : closedBall (0 : ℂ) ρ ⊆ ball 0 R :=
    fun _ hx => mem_ball.mpr ((mem_closedBall.mp hx).trans_lt hρR)
  have hBd : closedBall (0 : ℂ) d ⊆ ball 0 R :=
    fun _ hx => mem_ball.mpr (((mem_closedBall.mp hx).trans hdρ).trans_lt hρR)
  have hrC (q v : ℂ) (hq : q ∈ ball 0 R) (hv : v ∈ ball 0 R) :
      (∮ r in C(0,d), (a*q+b*r+c) * u (q,r,v) / (κ*q*v^2*r)) =
        contourConstant * ((a*q+c) * u (q,0,v) / (κ*q*v^2)) := by
    let F (r : ℂ) := (a*q+b*r+c) * u (q,r,v) / (κ*q*v^2)
    have hD : DifferentiableOn ℂ F (closedBall 0 d) := by
      intro r hr
      have hU := (facetRoot_analytic_axis u hu ⟨hq,hBd hr,hv⟩).2.1
      exact ((((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).add
        analyticAt_const).mul hU).differentiableAt.div_const _).differentiableWithinAt
    have hh := hD.circleIntegral_sub_inv_smul (mem_ball_self hd : (0 : ℂ) ∈ ball 0 d)
    have hF (r : ℂ) : (r - 0)⁻¹ • F r = (a*q+b*r+c) * u (q,r,v) / (κ*q*v^2*r) := by
      simp [F, smul_eq_mul, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]
    simp_rw [hF] at hh
    simpa [F, contourConstant, smul_eq_mul] using hh
  have hvC (q : ℂ) (hq : q ∈ ball 0 R) :
      (∮ v in C(0,ρ), (∮ r in C(0,d), (a*q+b*r+c) * u (q,r,v) / (κ*q*v^2*r))) =
        contourConstant^2 * ((a*q+c) / (κ*q * (2*u (q,0,0)))) := by
    have hD : DifferentiableOn ℂ (fun v : ℂ => u (q,0,v)) (closedBall 0 ρ) :=
      fun v hv => (facetRoot_analytic_axis u hu ⟨hq,h0,hB hv⟩).2.2.differentiableAt.differentiableWithinAt
    have hh := hD.deriv_eq_smul_circleIntegral hρ
    rw [facetRoot_equationDerivative δ φ ψ u hR hu hE q 0 hq h0] at hh
    calc
      _ = ∮ v in C(0,ρ), (contourConstant * ((a*q+c) / (κ*q))) * ((1/v^2) • u (q,0,v)) := by
        apply circleIntegral.integral_congr hρ.le
        intro v hv
        dsimp only
        rw [hrC q v hq (hB (sphere_subset_closedBall hv))]
        simp [smul_eq_mul, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]
      _ = (contourConstant * ((a*q+c) / (κ*q))) * (contourConstant * (1 / (2*u (q,0,0)))) := by
        rw [circleIntegral.integral_const_mul]
        simpa [contourConstant, smul_eq_mul] using
          congrArg (fun z : ℂ => (contourConstant * ((a*q+c) / (κ*q))) * z) hh
      _ = _ := by simp [pow_two, div_eq_mul_inv, mul_inv_rev]; ring
  let G (q : ℂ) := (a*q+c) / (κ * (2*u (q,0,0)))
  have hD : DifferentiableOn ℂ G (closedBall 0 ρ) := by
    intro q hq
    have h : (q,(0 : ℂ),(0 : ℂ)) ∈ facetRootDomain R := ⟨hB hq,h0,h0⟩
    have hU := (facetRoot_analytic_axis u hu h).1
    exact ((((analyticAt_const.mul analyticAt_id).add analyticAt_const).div
      (analyticAt_const.mul (analyticAt_const.mul hU))
        (mul_ne_zero hκ (mul_ne_zero two_ne_zero (hE _ h).2))).differentiableAt.differentiableWithinAt)
  have hh := hD.circleIntegral_sub_inv_smul (mem_ball_self hρ : (0 : ℂ) ∈ ball 0 ρ)
  calc
    _ = ∮ q in C(0,ρ), contourConstant^2 * ((q-0)⁻¹ • G q) := by
      apply circleIntegral.integral_congr hρ.le
      intro q hq
      dsimp only
      rw [hvC q (hB (sphere_subset_closedBall hq))]
      simp [G, smul_eq_mul, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]
    _ = contourConstant^2 * (contourConstant * G 0) := by
      rw [circleIntegral.integral_const_mul]
      exact congrArg (fun z : ℂ => contourConstant^2 * z) hh
    _ = _ := by simp [G, contourConstant, pow_succ, mul_assoc]

#print axioms facetSphere_latitude_period

end
end MumfordUpstream.CubicFacetPoleResidues
