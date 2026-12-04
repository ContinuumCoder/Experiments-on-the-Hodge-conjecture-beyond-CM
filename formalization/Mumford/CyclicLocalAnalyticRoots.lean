import Mumford.CyclicPeriodField
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Holomorphic roots of the nonvanishing factor of a cyclic-cover equation. -/

namespace Mumford.CyclicPeriodField

open Filter Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

/-- An analytic nonvanishing factor admits an analytic chosen root locally. -/
theorem exists_analytic_nth_root_at (f : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hf : AnalyticAt ℂ f a) (hf₀ : f a ≠ 0) (hn : 0 < n) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u a ∧ u a ≠ 0 ∧ ∀ᶠ x in 𝓝 a, u x ^ n = f x := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (f a) hn
  have hc₀ : c ≠ 0 := by
    intro h
    rw [h,zero_pow (Nat.ne_of_gt hn)] at hc
    exact hf₀ hc.symm
  let g (x : ℂ) := f x / f a
  have hg : AnalyticAt ℂ g a := hf.div analyticAt_const hf₀
  have hg₁ : g a = 1 := div_self hf₀
  have hlog : AnalyticAt ℂ (fun x => Complex.log (g x)) a :=
    hg.clog (by rw [hg₁]; exact Complex.one_mem_slitPlane)
  let u (x : ℂ) := c * Complex.exp ((n : ℂ)⁻¹ * Complex.log (g x))
  have hU : AnalyticAt ℂ u a := analyticAt_const.mul
    ((analyticAt_const.mul hlog).cexp)
  have hNZ : ∀ᶠ x in 𝓝 a, g x ≠ 0 := hg.continuousAt.preimage_mem_nhds
    ((isOpen_compl_singleton (x := (0 : ℂ))).mem_nhds (by simp [hg₁]))
  refine ⟨u,hU,mul_ne_zero hc₀ (Complex.exp_ne_zero _),?_⟩
  filter_upwards [hNZ] with x hx
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  dsimp only [u]
  rw [mul_pow,hc,← Complex.exp_nat_mul,← mul_assoc,mul_inv_cancel₀ hnc,one_mul,Complex.exp_log hx]
  change f a * (f x / f a) = f x
  rw [mul_comm,div_mul_cancel₀ _ hf₀]

/-- On a punctured neighborhood, a quotient with at least as many
uniformizer powers in its numerator extends holomorphically. -/
theorem analytic_extension_of_canceled_uniformizer
    (u v : ℂ → ℂ) (a b : ℕ) (hu : AnalyticAt ℂ u 0)
    (hv : AnalyticAt ℂ v 0) (hv₀ : v 0 ≠ 0) (hab : b ≤ a) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧
      f =ᶠ[𝓝[≠] (0 : ℂ)] (fun s => s ^ a * u s / (s ^ b * v s)) := by
  let f (s : ℂ) := s ^ (a-b) * (u s / v s)
  have hf : AnalyticAt ℂ f 0 := (analyticAt_id.pow _).mul (hu.div hv hv₀)
  refine ⟨f,hf,?_⟩
  have h₀ : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 := self_mem_nhdsWithin
  have hV : ∀ᶠ s in 𝓝[≠] (0 : ℂ), v s ≠ 0 := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    exact hv.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hv₀)
  filter_upwards [h₀,hV] with s hs hv'
  have h : s ^ a = s ^ b * s ^ (a-b) := by
    rw [← pow_add, Nat.add_sub_of_le hab]
  change s ^ (a-b) * (u s / v s) = s ^ a * u s / (s ^ b * v s)
  rw [h]
  field_simp [pow_ne_zero b hs,hv']

#print axioms exists_analytic_nth_root_at
#print axioms analytic_extension_of_canceled_uniformizer

end

end Mumford.CyclicPeriodField
