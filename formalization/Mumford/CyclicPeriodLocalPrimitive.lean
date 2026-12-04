import Mumford.CyclicPeriodSecondKind
import Mathlib.Analysis.Complex.HasPrimitives

/-! The meromorphic primitives in the finite and reciprocal charts of
the varying cyclic-cover differential. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology Set Metric

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- An analytic coefficient on a complex disk has an analytic primitive near its centre. -/
theorem exists_analytic_primitive_at_zero (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ ∀ᶠ s in 𝓝 (0:ℂ), HasDerivAt A (f s) s := by
  obtain ⟨δ,hδ,hδf⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  have hF : DifferentiableOn ℂ f (Metric.ball (0:ℂ) δ) := fun z hz =>
    (hδf (Metric.mem_ball.mp hz)).differentiableAt.differentiableWithinAt
  obtain ⟨A,hA⟩ := hF.isExactOn_ball
  have hDiff : DifferentiableOn ℂ A (Metric.ball (0:ℂ) δ) :=
    fun z hz => (hA z hz).differentiableAt.differentiableWithinAt
  refine ⟨A, ?_, ?_⟩
  · exact hDiff.analyticOnNhd Metric.isOpen_ball _ (Metric.mem_ball_self hδ)
  · exact Filter.Eventually.mono (Metric.ball_mem_nhds (0:ℂ) hδ) (fun z hz => hA z hz)

/-- A double pole with vanishing Laurent residue has a local primitive
with at most a simple pole. The principal part is `-H(0)/s`. -/
theorem exists_primitive_of_double_pole_zero_residue (H : ℂ → ℂ) (hH : AnalyticAt ℂ H 0)
    (hH' : HasDerivAt H 0 0) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ ∀ᶠ s in 𝓝[≠] (0:ℂ),
      HasDerivAt (fun z => A z - H 0 / z) (H s / s^2) s := by
  obtain ⟨g,hg,hTaylor⟩ := hH.exists_eventuallyEq_sum_add_pow_mul 2
  have hTaylor' : ∀ᶠ s in 𝓝 (0:ℂ), H s = H 0+s^2*g s := by
    filter_upwards [hTaylor] with s hs
    simpa [Finset.sum_range_succ,iteratedDeriv_one,hH'.deriv,smul_eq_mul] using hs
  obtain ⟨A,hA,hPrim⟩ := exists_analytic_primitive_at_zero g hg
  refine ⟨A,hA,?_⟩
  have hS : ∀ᶠ s in 𝓝[≠] (0:ℂ), s ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hS,hTaylor'.filter_mono nhdsWithin_le_nhds,hPrim.filter_mono nhdsWithin_le_nhds] with s hs hT hP
  have hInv := ((hasDerivAt_id s).inv hs).const_mul (H 0)
  have hD : HasDerivAt (fun z => A z - H 0 / z) (g s - H 0 * (-1/s^2)) s := by
    simpa [id_eq,div_eq_mul_inv,inv_pow,Pi.sub_def] using hP.sub hInv
  convert hD using 1
  rw [hT]
  field_simp [hs] <;> ring

/-- At a finite branch chart, a primitive of the actual variation can
be chosen so multiplication by the covering coordinate removes its pole. -/
theorem branchVelocity_finite_meromorphic_primitive (b : CoverType) (p v : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (i : IncidenceIndex) (u : ℂ → ℂ) (hu : AnalyticAt ℂ u (p i))
    (hu₀ : u (p i) ≠ 0) :
    ∃ G A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧
      (A =ᶠ[𝓝[≠] (0:ℂ)] fun s => (s*u (branchParameter b p i s))*G s) ∧
      ∀ᶠ s in 𝓝[≠] (0:ℂ), HasDerivAt G
        (finiteBranchDifferentialCoefficient (p i) (ramificationIndex b i) 1
          (periodVelocityPolynomial b p v) (markedDivisorPolynomial p) (u ∘ branchParameter b p i) s) s := by
  let T := branchParameter b p i
  obtain ⟨H,hH,hH',hCoeff⟩ := branchVelocity_finite_residue_zero b p v hp i u hu hu₀
  obtain ⟨P,hP,hD⟩ := exists_primitive_of_double_pole_zero_residue H hH hH'
  let G (s : ℂ) := P s-H 0/s
  let A (s : ℂ) := u (T s) * (s*P s-H 0)
  have hT₀ : T 0 = p i := by
    change p i+(0:ℂ)^ramificationIndex b i = p i
    rw [zero_pow (by have := ramificationIndex_ge_two b i; omega),add_zero]
  have hT : AnalyticAt ℂ T 0 := analyticAt_const.add (analyticAt_id.pow _)
  have hU : AnalyticAt ℂ (u ∘ T) 0 := (hT₀.symm ▸ hu).comp hT
  have hA : AnalyticAt ℂ A 0 := hU.mul ((analyticAt_id.mul hP).sub analyticAt_const)
  have hS : ∀ᶠ s in 𝓝[≠] (0:ℂ), s ≠ 0 := self_mem_nhdsWithin
  refine ⟨G,A,hA,?_ ,?_⟩
  · filter_upwards [hS] with s hs
    change u (T s)*(s*P s-H 0) = (s*u (T s))*(P s-H 0/s)
    field_simp [hs]
  · filter_upwards [hS,hD,hCoeff] with s hs hd hc
    rw [hc,mul_div_cancel_left₀ _ (pow_ne_zero 2 hs)] at hd
    exact hd

theorem branchVelocity_infinity_analytic_primitive (b : CoverType) (p v : IncidenceIndex → ℂ)
    (u : ℂ → ℂ) (hu : AnalyticAt ℂ u 0) (hu₀ : u 0 ≠ 0) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ ∀ᶠ s in 𝓝[≠] (0:ℂ), HasDerivAt A
      (infinityDifferentialCoefficient 1 (periodVelocityPolynomial b p v)
        (markedDivisorPolynomial p) u s) s := by
  obtain ⟨g,hg,hEq⟩ := branchVelocity_infinity_regular b p v u hu hu₀
  obtain ⟨A,hA,hD⟩ := exists_analytic_primitive_at_zero g hg
  refine ⟨A,hA,?_⟩
  filter_upwards [hD.filter_mono nhdsWithin_le_nhds,hEq] with s hs he
  rw [he]
  exact hs

#print axioms exists_primitive_of_double_pole_zero_residue
#print axioms branchVelocity_finite_meromorphic_primitive
#print axioms branchVelocity_infinity_analytic_primitive

end

end Mumford.CyclicPeriodField
