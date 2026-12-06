import MumfordUpstream.CubicFacetPoleResidues
import Mumford.CyclicLocalAnalyticRoots
import Mathlib.Analysis.Complex.CauchyIntegral
import MumfordUpstream.IteratedCircleResidue

/-! The actual contour on the quadratic axis curve detects the
constant coefficient of the facet residue. -/

namespace MumfordUpstream.CubicFacetPoleResidues

open Complex Filter Metric Polynomial Set Topology Mumford.Cubic
open Mumford.CyclicPeriodField

noncomputable section

set_option maxHeartbeats 1400000

private theorem eval_analyticAt (f : ℂ[X]) (x : ℂ) : AnalyticAt ℂ (fun q => f.eval q) x := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simpa only [eval_add, Pi.add_def] using hf.add hg
  | monomial n c =>
    simpa only [eval_monomial, Pi.mul_def] using
      (analyticAt_const.mul (analyticAt_id.pow n) :
        AnalyticAt ℂ (fun q : ℂ => c * q ^ n) x)

/-- On either branch above the unramified value zero, the residue
is measured by the ordinary complex circle integral. This applies to
each quartic axis test at the two actual Newton singularities. -/
theorem exists_axis_puncture_integral (κ δ a c : ℂ) (hκ : κ ≠ 0)
    (φ : NewtonAxis → ℂ[X]) (h : QuarticFaceTests δ φ) (i : NewtonAxis) :
    ∃ (u : ℂ → ℂ) (R : ℝ), 0 < R ∧ u 0 ≠ 0 ∧
      (∀ q ∈ ball (0 : ℂ) R, (u q)^2 + (φ i).eval q + δ = 0) ∧
      ∀ r : ℝ, 0 < r → r < R →
        (∮ q in C(0, r), ellipticResidueCoefficient κ a c (u q) q) =
          (2 * (Real.pi : ℂ) * Complex.I) * (-c / (κ * (2 * u 0))) := by
  let S (q : ℂ) := -((φ i).eval q + δ)
  have hS : AnalyticAt ℂ S 0 :=
    ((eval_analyticAt (φ i) 0).add analyticAt_const).neg
  have hS₀ : S 0 ≠ 0 := by
    simp [S, ← coeff_zero_eq_eval_zero, h.const i, h.delta_ne_zero]
  obtain ⟨u, hu, hu₀, hU⟩ := exists_analytic_nth_root_at S 0 2 hS hS₀ (by decide)
  let H (q : ℂ) := -(a * q + c) / (κ * (2 * u q))
  have hH : AnalyticAt ℂ H 0 :=
    (((analyticAt_const.mul analyticAt_id).add analyticAt_const).neg).div
      (analyticAt_const.mul (analyticAt_const.mul hu)) (by exact mul_ne_zero hκ (mul_ne_zero two_ne_zero hu₀))
  obtain ⟨R, hR, hDisk⟩ := Metric.eventually_nhds_iff.mp (hU.and hH.eventually_analyticAt)
  refine ⟨u, R, hR, hu₀, ?_, fun r hr hlt => ?_⟩
  · intro q hq
    have hh := (hDisk (mem_ball.mp hq)).1
    unfold S at hh
    linear_combination hh
  · have hDiff : DifferentiableOn ℂ H (closedBall 0 r) := by
      intro q hq
      exact ((hDisk ((mem_closedBall.mp hq).trans_lt hlt)).2.differentiableAt).differentiableWithinAt
    have hEq (q : ℂ) : (q - 0)⁻¹ • H q = ellipticResidueCoefficient κ a c (u q) q := by
      simp [H, ellipticResidueCoefficient, smul_eq_mul, div_eq_mul_inv, mul_inv_rev,
        mul_assoc, mul_comm, mul_left_comm]
    have hIntegral := hDiff.circleIntegral_sub_inv_smul (mem_ball_self hr : (0 : ℂ) ∈ ball 0 r)
    simp_rw [hEq] at hIntegral
    simpa [H, smul_eq_mul] using hIntegral

#print axioms exists_axis_puncture_integral

/-- On the slice (p=0) the three transverse punctures near one
quadratic root give an iterated contour detecting the constant term of
the numerator. Coordinates on the slice are (q,r) and the equation. -/
theorem exists_facet_threeAxis_period (κ δ a b c : ℂ) (hκ : κ ≠ 0) (hδ : δ ≠ 0)
    (φ ψ : ℂ[X]) (hφ : φ.eval 0 = 0) (hψ : ψ.eval 0 = 0) :
    ∃ (z : ℂ → ℂ → ℂ → ℂ) (R : ℝ), 0 < R ∧ z 0 0 0 ≠ 0 ∧
      (∀ q ∈ ball (0 : ℂ) R, ∀ r ∈ ball (0 : ℂ) R, ∀ u ∈ ball (0 : ℂ) R,
        facetEquation κ δ φ ψ (z q r u) 0 q r = u ∧ z q r u ≠ 0) ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < R →
        (∮ q in C(0, ρ), (∮ r in C(0, ρ), (∮ u in C(0, ρ),
          (-(a * q + b * r + c) / (κ * (2 * z q r u))) / (q * r * u)))) =
          (2 * (Real.pi : ℂ) * Complex.I) ^ 3 * (-c / (κ * (2 * z 0 0 0))) := by
  let S (x : ℂ × ℂ × ℂ) := x.2.2 - φ.eval x.1 - ψ.eval x.2.1 - δ
  have hS₀ : S 0 = -δ := by simp [S, hφ, hψ]
  have hSC : Continuous S :=
    ((continuous_snd.snd.sub (φ.continuous.comp continuous_fst)).sub
      (ψ.continuous.comp continuous_snd.fst)).sub continuous_const
  obtain ⟨t,ht,ht₀,htEq⟩ := exists_analytic_nth_root_at (fun w => w) (-δ) 2
    analyticAt_id (neg_ne_zero.mpr hδ) (by decide)
  have hValid : ∀ᶠ w in 𝓝 (-δ), t w ^ 2 = w ∧ AnalyticAt ℂ t w ∧ t w ≠ 0 :=
    htEq.and (ht.eventually_analyticAt.and
      (ht.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds ht₀)))
  have hNear : ∀ᶠ x in 𝓝 (0 : ℂ × ℂ × ℂ),
      t (S x) ^ 2 = S x ∧ AnalyticAt ℂ t (S x) ∧ t (S x) ≠ 0 := by
    have h := hSC.continuousAt (x := (0 : ℂ × ℂ × ℂ))
    change Tendsto S (𝓝 0) (𝓝 (S 0)) at h
    rw [hS₀] at h
    exact h.eventually hValid
  obtain ⟨R,hR,hBall⟩ := Metric.eventually_nhds_iff.mp hNear
  let z (q r u : ℂ) := t (S (q,r,u))
  have hz₀ : z 0 0 0 ≠ 0 := by
    change t (S 0) ≠ 0
    rw [hS₀]
    exact ht₀
  have hCube (q r u : ℂ) (hq : q ∈ ball 0 R) (hr : r ∈ ball 0 R) (hu : u ∈ ball 0 R) :
      z q r u ^ 2 = S (q,r,u) ∧ AnalyticAt ℂ t (S (q,r,u)) ∧ z q r u ≠ 0 := by
    apply hBall
    change dist ((q,r,u) : ℂ × ℂ × ℂ) 0 < R
    rw [Prod.dist_eq, Prod.dist_eq]
    exact max_lt (mem_ball.mp hq) (max_lt (mem_ball.mp hr) (mem_ball.mp hu))
  refine ⟨z,R,hR,hz₀,?_,?_⟩
  · intro q hq r hr u hu
    have h := hCube q r u hq hr hu
    refine ⟨?_,h.2.2⟩
    change z q r u ^ 2 + κ * 0 * q * r + φ.eval q + ψ.eval r + δ = u
    rw [h.1]
    simp [S] <;> ring
  · intro ρ hρ hρR
    let F (q r u : ℂ) := -(a * q + b * r + c) / (κ * (2 * z q r u))
    have hB : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) R :=
      fun q hq => mem_ball.mpr ((mem_closedBall.mp hq).trans_lt hρR)
    have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
    have hQ : DifferentiableOn ℂ (fun q => F q 0 0) (closedBall 0 ρ) := by
      intro q hq
      have h := hCube q 0 0 (hB hq) h0 h0
      have hBase : AnalyticAt ℂ (fun x : ℂ => S (x,0,0)) q := by
        change AnalyticAt ℂ
          (((fun _ : ℂ => (0 : ℂ)) - (fun x => φ.eval x)) - (fun _ => ψ.eval 0) - (fun _ => δ)) q
        exact ((analyticAt_const.sub (eval_analyticAt φ q)).sub analyticAt_const).sub analyticAt_const
      have hL : AnalyticAt ℂ (fun x => z x 0 0) q :=
        AnalyticAt.comp (g := t) (f := fun x : ℂ => S (x,0,0)) h.2.1 hBase
      exact (((((analyticAt_const.mul analyticAt_id).add analyticAt_const).add analyticAt_const).neg).div
        (analyticAt_const.mul (analyticAt_const.mul hL))
        (mul_ne_zero hκ (mul_ne_zero two_ne_zero h.2.2))).differentiableAt.differentiableWithinAt
    have hR' (q : ℂ) (hq : q ∈ closedBall 0 ρ) :
        DifferentiableOn ℂ (fun r => F q r 0) (closedBall 0 ρ) := by
      intro r hr
      have h := hCube q r 0 (hB hq) (hB hr) h0
      have hBase : AnalyticAt ℂ (fun x : ℂ => S (q,x,0)) r := by
        change AnalyticAt ℂ
          ((fun _ : ℂ => 0 - φ.eval q) - (fun x => ψ.eval x) - (fun _ => δ)) r
        exact (analyticAt_const.sub (eval_analyticAt ψ r)).sub analyticAt_const
      have hL : AnalyticAt ℂ (fun x => z q x 0) r :=
        AnalyticAt.comp (g := t) (f := fun x : ℂ => S (q,x,0)) h.2.1 hBase
      exact (((((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).add analyticAt_const).neg)).div
        (analyticAt_const.mul (analyticAt_const.mul hL))
        (mul_ne_zero hκ (mul_ne_zero two_ne_zero h.2.2))).differentiableAt.differentiableWithinAt
    have hU' (q : ℂ) (hq : q ∈ closedBall 0 ρ) (r : ℂ) (hr : r ∈ closedBall 0 ρ) :
        DifferentiableOn ℂ (F q r) (closedBall 0 ρ) := by
      intro u hu
      have h := hCube q r u (hB hq) (hB hr) (hB hu)
      have hBase : AnalyticAt ℂ (fun x : ℂ => S (q,r,x)) u := by
        change AnalyticAt ℂ (id - (fun _ : ℂ => φ.eval q) - (fun _ => ψ.eval r) - (fun _ => δ)) u
        exact ((analyticAt_id.sub analyticAt_const).sub analyticAt_const).sub analyticAt_const
      have hL : AnalyticAt ℂ (z q r) u :=
        AnalyticAt.comp (g := t) (f := fun x : ℂ => S (q,r,x)) h.2.1 hBase
      exact ((analyticAt_const.div (analyticAt_const.mul (analyticAt_const.mul hL))
        (mul_ne_zero hκ (mul_ne_zero two_ne_zero h.2.2))).differentiableAt.differentiableWithinAt)
    have h := MumfordUpstream.IteratedCircleResidue.circleIntegrals_three_logarithmic ρ hρ F hQ hR' hU'
    simpa [F] using h

#print axioms exists_facet_threeAxis_period

end

end MumfordUpstream.CubicFacetPoleResidues
