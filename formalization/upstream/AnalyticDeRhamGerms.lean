import MumfordUpstream.NormalChartLogDifferential
import OAI.Analysis.DifferentialForms.HolomorphicPoincare

/-! Ordinary holomorphic exterior differentiation on actual function
germs, with the analytic Poincaré lemma in every positive degree. -/

namespace MumfordUpstream.LogarithmicMeridian

open Filter Set ContinuousAlternatingMap
open scoped Topology ContDiff
open OAI.Analysis.DifferentialForms.HolomorphicPoincare.DifferentialForm

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private abbrev Forms (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) :=
  E [⋀^Fin n]→L[ℂ] ℂ

/-- Differentiation is well defined on germs, since the derivative of
neighborhood-equal representatives is neighborhood-equal. -/
def exteriorDerivativeGerm (n : ℕ) (x : E) :
    Germ (𝓝 x) (Forms E n) → Germ (𝓝 x) (Forms E (n+1)) :=
  Quotient.map extDeriv (by
    intro f g h
    have he : f =ᶠ[𝓝 x] g := h
    exact (he.fderiv (𝕜 := ℂ)).mono (fun _ hx =>
      congrArg ContinuousAlternatingMap.alternatizeUncurryFin hx))

theorem exteriorDerivativeGerm_square (n : ℕ) (x : E) (a : E → Forms E n)
    (ha : AnalyticAt ℂ a x) :
    exteriorDerivativeGerm (n+1) x (exteriorDerivativeGerm n x (a : Germ (𝓝 x) (Forms E n))) = 0 := by
  apply Germ.coe_eq.mpr
  filter_upwards [ha.eventually_analyticAt] with z hz
  change extDeriv (extDeriv a) z = 0
  have h₂ : ContDiffAt ℂ 2 a z := hz.contDiffAt
  exact extDeriv_extDeriv_apply h₂ (by simp)

/-- A closed analytic zero-form germ is its actual constant value. -/
theorem exteriorDerivativeGerm_zeroForm_constant (x : E) (a : E → Forms E 0)
    (ha : AnalyticAt ℂ a x)
    (hc : exteriorDerivativeGerm 0 x (a : Germ (𝓝 x) (Forms E 0)) = 0) :
    ∀ᶠ y in 𝓝 x, a y = a x := by
  have hd : ∀ᶠ z in 𝓝 x, extDeriv a z = 0 := Germ.coe_eq.mp hc
  obtain ⟨r,hr,hrs⟩ := Metric.mem_nhds_iff.mp (inter_mem ha.eventually_analyticAt hd)
  let A := translateForm x a
  have hA := analyticOnNhd_translateForm x r a (fun _ h => (hrs h).1)
  have hAd : Set.EqOn (extDeriv A) 0 (Metric.ball 0 r) := by
    intro y hy
    have hx : x + y ∈ Metric.ball x r := (add_mem_ball_iff x y r).mpr hy
    rw [extDeriv_translateForm x a y (hrs hx).1.differentiableAt]
    exact (hrs hx).2
  have hS := (convex_ball (0 : E) r).starConvex (Metric.mem_ball_self hr)
  have hEq := OAI.Analysis.DifferentialForms.Poincare.DifferentialForm.zeroForm_eq_at_zero_of_closedOn
    A Metric.isOpen_ball hS (hA.contDiffOn Metric.isOpen_ball.uniqueDiffOn) hAd
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have hmem : y - x ∈ Metric.ball 0 r := (mem_ball_iff_sub_mem_ball x y r).mp hy
  have h := hEq hmem
  change a (x + (y - x)) = a (x + 0) at h
  rw [show x + (y-x) = y by abel,add_zero] at h
  exact h

variable [FiniteDimensional ℂ E]

/-- The analytic Poincaré lemma on the actual exterior-form germs. -/
theorem exists_exteriorDerivativeGerm_of_closed (n : ℕ) (x : E) (a : E → Forms E (n+1))
    (ha : AnalyticAt ℂ a x)
    (hc : exteriorDerivativeGerm (n+1) x (a : Germ (𝓝 x) (Forms E (n+1))) = 0) :
    ∃ b : E → Forms E n, AnalyticAt ℂ b x ∧
      exteriorDerivativeGerm n x (b : Germ (𝓝 x) (Forms E n)) = a := by
  have hd : ∀ᶠ z in 𝓝 x, extDeriv a z = 0 := Germ.coe_eq.mp hc
  obtain ⟨r,hr,hrs⟩ := Metric.mem_nhds_iff.mp (inter_mem ha.eventually_analyticAt hd)
  obtain ⟨ρ,hρ,_,b,hb,hdb⟩ := exists_analyticOnNhd_primitive_on_smaller_centered_ball n hr a
    (fun _ h => (hrs h).1) (fun _ h => (hrs h).2)
  have hρ' : 0 < (ρ : ℝ) := by exact_mod_cast hρ
  refine ⟨b,hb x (Metric.mem_ball_self hρ'),Germ.coe_eq.mpr ?_⟩
  filter_upwards [Metric.ball_mem_nhds x hρ'] with z hz
  exact hdb hz

#print axioms exteriorDerivativeGerm_square
#print axioms exteriorDerivativeGerm_zeroForm_constant
#print axioms exists_exteriorDerivativeGerm_of_closed

end
end MumfordUpstream.LogarithmicMeridian
