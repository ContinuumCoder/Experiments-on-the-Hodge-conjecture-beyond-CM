import Mathlib.Analysis.Complex.CauchyIntegral

/-! The concentric three-circle period of a separately holomorphic
coefficient records the constant term of its three logarithmic factors. -/

namespace MumfordUpstream.IteratedCircleResidue

open Complex Metric Set

noncomputable section

private abbrev turn : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private theorem circleIntegral_div_at_centre (R : ℝ) (hR : 0 < R)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (closedBall 0 R)) :
    (∮ z in C(0, R), f z / z) = turn * f 0 := by
  have h := hf.circleIntegral_sub_inv_smul (mem_ball_self hR : (0 : ℂ) ∈ ball 0 R)
  simpa only [sub_zero, smul_eq_mul, div_eq_inv_mul] using h

/-- Three circles in the coordinates of a regular chart detect the
value at their common centre. All radii are positive. -/
theorem circleIntegrals_three_logarithmic (R : ℝ) (hR : 0 < R) (F : ℂ → ℂ → ℂ → ℂ)
    (hq : DifferentiableOn ℂ (fun q => F q 0 0) (closedBall 0 R))
    (hr : ∀ q ∈ closedBall (0 : ℂ) R, DifferentiableOn ℂ (fun r => F q r 0) (closedBall 0 R))
    (hu : ∀ q ∈ closedBall (0 : ℂ) R, ∀ r ∈ closedBall (0 : ℂ) R,
      DifferentiableOn ℂ (F q r) (closedBall 0 R)) :
    (∮ q in C(0, R), (∮ r in C(0, R), (∮ u in C(0, R), F q r u / (q * r * u)))) =
      turn ^ 3 * F 0 0 0 := by
  have hTurn : DifferentiableOn ℂ (fun _ : ℂ => turn) (closedBall 0 R) := differentiableOn_const turn
  have hInner (q : ℂ) (hq' : q ∈ closedBall (0 : ℂ) R)
      (r : ℂ) (hr' : r ∈ closedBall (0 : ℂ) R) :
      (∮ u in C(0, R), F q r u / (q * r * u)) = turn * (F q r 0 / (q * r)) := by
    have hf := (hu q hq' r hr').mul_const (q * r)⁻¹
    have h := circleIntegral_div_at_centre R hR (fun u => F q r u * (q * r)⁻¹) hf
    simpa only [← div_eq_mul_inv, div_div] using h
  have hMid (q : ℂ) (hq' : q ∈ closedBall (0 : ℂ) R) :
      (∮ r in C(0, R), (∮ u in C(0, R), F q r u / (q * r * u))) =
        turn * (turn * F q 0 0 / q) := by
    calc
      _ = ∮ r in C(0, R), (turn * F q r 0 / q) / r := by
        apply circleIntegral.integral_congr hR.le
        intro r hSphere
        change (∮ u in C(0, R), F q r u / (q * r * u)) = (turn * F q r 0 / q) / r
        rw [hInner q hq' r (sphere_subset_closedBall hSphere), div_div, mul_div_assoc]
      _ = _ := by
        apply circleIntegral_div_at_centre R hR
        exact (hTurn.mul (hr q hq')).mul_const q⁻¹
  calc
    _ = ∮ q in C(0, R), (turn * (turn * F q 0 0)) / q := by
      apply circleIntegral.integral_congr hR.le
      intro q hSphere
      change (∮ r in C(0, R), (∮ u in C(0, R), F q r u / (q * r * u))) = (turn * (turn * F q 0 0)) / q
      rw [hMid q (sphere_subset_closedBall hSphere)]
      simp only [div_eq_mul_inv, mul_assoc]
    _ = turn * (turn * (turn * F 0 0 0)) :=
      circleIntegral_div_at_centre R hR _
        (hTurn.mul (hTurn.mul hq))
    _ = _ := by ring

#print axioms circleIntegrals_three_logarithmic

end

end MumfordUpstream.IteratedCircleResidue
