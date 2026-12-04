import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A descended numerator on the affine base is quadratic if, after
the reciprocal-coordinate weight two transition, it is regular at infinity. -/

namespace Mumford.CyclicPeriodField

open Filter Set Topology

private theorem analyticAt_dslope_zero {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    AnalyticAt ℂ (dslope g 0) 0 := by
  let U := {z : ℂ | DifferentiableAt ℂ g z}
  have hU : U ∈ 𝓝 0 := hg.eventually_analyticAt.mono (fun _ hx => hx.differentiableAt)
  have hdiff : DifferentiableOn ℂ g U := fun _ hz => hz.differentiableWithinAt
  exact ((Complex.differentiableOn_dslope hU).mpr hdiff).analyticAt hU

/-- The local order bound at infinity, together with entire descent on the
affine base, identifies the numerator of an inverse-character primitive. -/
theorem quadratic_of_reciprocal_regular {h g : ℂ → ℂ} (hh : Differentiable ℂ h)
    (hg : AnalyticAt ℂ g 0) (hInfinity : ∀ᶠ s in 𝓝[≠] (0 : ℂ), g s = s ^ 2 * h s⁻¹) :
    ∃ a b c : ℂ, ∀ t, h t = a * t ^ 2 + b * t + c := by
  let a := g 0
  let g₁ := dslope g 0
  let b := g₁ 0
  let g₂ := dslope g₁ 0
  let f : ℂ → ℂ := fun t => h t - a * t ^ 2 - b * t
  have hf : Differentiable ℂ f := by
    dsimp [f]
    fun_prop
  have hg₂ : ContinuousAt g₂ 0 := (analyticAt_dslope_zero (analyticAt_dslope_zero hg)).continuousAt
  have hlocal : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s⁻¹ = g₂ s := by
    filter_upwards [hInfinity, self_mem_nhdsWithin] with s hs hs₀
    have hne : s ≠ 0 := hs₀
    have h₁ : s * g₁ s = g s - a := by
      simpa [g₁,a,smul_eq_mul] using sub_smul_dslope g (0 : ℂ) s
    have h₂ : s * g₂ s = g₁ s - b := by
      simpa [g₂,b,smul_eq_mul] using sub_smul_dslope g₁ (0 : ℂ) s
    have h₃ : s ^ 2 * h s⁻¹ = a + s * b + s ^ 2 * g₂ s := by
      rw [← hs]
      calc
        g s = a + s * g₁ s := by rw [h₁]; ring
        _ = a + s * (b + s * g₂ s) := by rw [h₂]; ring
        _ = _ := by ring
    calc
      f s⁻¹ = (s ^ 2 * h s⁻¹ - a - s * b) / s ^ 2 := by
        dsimp [f]
        field_simp [hne]
      _ = g₂ s := by rw [h₃]; field_simp [hne]; ring
  have hinv : Tendsto (fun t : ℂ => t⁻¹) (cocompact ℂ) (𝓝[≠] (0 : ℂ)) :=
    Metric.cobounded_eq_cocompact (α := ℂ) ▸ Filter.tendsto_inv₀_cobounded'
  have hcomp : (fun t : ℂ => f t) =ᶠ[cocompact ℂ] fun t => g₂ t⁻¹ := by
    filter_upwards [hinv.eventually hlocal] with t ht
    simpa only [inv_inv] using ht
  have hlim : Tendsto f (cocompact ℂ) (𝓝 (g₂ 0)) :=
    (hg₂.tendsto.comp (hinv.mono_right nhdsWithin_le_nhds)).congr' hcomp.symm
  refine ⟨a,b,g₂ 0,fun t => ?_⟩
  have ht := hf.apply_eq_of_tendsto_cocompact t hlim
  change h t - a * t ^ 2 - b * t = g₂ 0 at ht
  calc
    h t = (h t - a * t ^ 2 - b * t) + a * t ^ 2 + b * t := by ring
    _ = _ := by rw [ht]; ring

#print axioms quadratic_of_reciprocal_regular

end Mumford.CyclicPeriodField
