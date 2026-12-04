import Mumford.CyclicPeriodLocalPrimitive
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.MeanValue

/-! Any primitive on the punctured curve charts has the same extension
behavior as the explicitly constructed local primitive. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology Set Metric

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem isPreconnected_punctured_complex_ball (r : ℝ) (hr : 0 < r) :
    IsPreconnected (Metric.ball (0:ℂ) r \ ({0} : Set ℂ)) := by
  let f : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall (0:ℂ) r
  have hS : f.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hT : f.target = Metric.ball (0:ℂ) r := OpenPartialHomeomorph.univBall_target _ hr
  have h₀ : f 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hf : Continuous f := OpenPartialHomeomorph.continuous_univBall _ _
  have hi : Function.Injective f := fun a b h => f.injOn (by rw [hS]; trivial) (by rw [hS]; trivial) h
  have hI : f '' (({0} : Set ℂ)ᶜ) = Metric.ball (0:ℂ) r \ ({0} : Set ℂ) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨hT ▸ f.map_source (by rw [hS]; trivial),?_⟩
      intro h
      have h1 : f x = f 0 := (Set.mem_singleton_iff.mp h).trans h₀.symm
      exact hx (Set.mem_singleton_iff.mpr (hi h1))
    · intro hz
      have hzT : z ∈ f.target := hT.symm ▸ hz.1
      refine ⟨f.symm z,?_,f.right_inv hzT⟩
      intro h
      have hh : f.symm z = 0 := Set.mem_singleton_iff.mp h
      exact hz.2 (Set.mem_singleton_iff.mpr ((f.right_inv hzT).symm.trans (by rw [hh,h₀])))
  have hRank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank,Complex.finrank_real_complex]
    norm_num
  rw [← hI]
  exact (isConnected_compl_singleton_of_one_lt_rank hRank (0:ℂ)).2.image f hf.continuousOn

private theorem eventually_eq_add_const_of_same_punctured_derivative (P U F : ℂ → ℂ)
    (hP : ∀ᶠ z in 𝓝[≠] (0:ℂ), HasDerivAt P (F z) z)
    (hU : ∀ᶠ z in 𝓝[≠] (0:ℂ), HasDerivAt U (F z) z) :
    ∃ c : ℂ, U =ᶠ[𝓝[≠] (0:ℂ)] (fun z => P z+c) := by
  have hBoth := hU.and hP
  rw [eventually_nhdsWithin_iff] at hBoth
  obtain ⟨r,hr,hBoth'⟩ := Metric.eventually_nhds_iff.mp hBoth
  let B := Metric.ball (0:ℂ) r \ ({0} : Set ℂ)
  have hOpen : IsOpen B := Metric.isOpen_ball.sdiff isClosed_singleton
  have hpre : IsPreconnected B := isPreconnected_punctured_complex_ball r hr
  have hU' : DifferentiableOn ℂ U B := fun z hz =>
    ((hBoth' (Metric.mem_ball.mp hz.1) hz.2).1).differentiableAt.differentiableWithinAt
  have hP' : DifferentiableOn ℂ P B := fun z hz =>
    ((hBoth' (Metric.mem_ball.mp hz.1) hz.2).2).differentiableAt.differentiableWithinAt
  have hEq : Set.EqOn (deriv U) (deriv P) B := fun z hz =>
    let h := hBoth' (Metric.mem_ball.mp hz.1) hz.2
    h.1.deriv.trans h.2.deriv.symm
  obtain ⟨c,hc⟩ := hOpen.exists_eq_add_of_deriv_eq hpre hU' hP' hEq
  refine ⟨c,?_⟩
  have hB₁ : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∈ Metric.ball (0:ℂ) r :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hr)
  have hB₂ : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∉ ({0} : Set ℂ) := self_mem_nhdsWithin
  filter_upwards [hB₁,hB₂] with z hz₁ hz₂
  exact hc ⟨hz₁,hz₂⟩

/-- The primitive of the actual velocity differential, if supplied on a
punctured finite ramification chart, extends after multiplying by `y`. -/
theorem finite_branch_velocity_primitive_extends_after_multiplying (b : CoverType)
    (p v : IncidenceIndex → ℂ) (hp : Function.Injective p) (i : IncidenceIndex)
    (u : ℂ → ℂ) (hu : AnalyticAt ℂ u (p i)) (hu₀ : u (p i) ≠ 0) (U : ℂ → ℂ)
    (hU : ∀ᶠ s in 𝓝[≠] (0:ℂ), HasDerivAt U
      (finiteBranchDifferentialCoefficient (p i) (ramificationIndex b i) 1
        (periodVelocityPolynomial b p v) (markedDivisorPolynomial p) (u ∘ branchParameter b p i) s) s) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧
      A =ᶠ[𝓝[≠] (0:ℂ)] fun s => (s*u (branchParameter b p i s))*U s := by
  obtain ⟨P,A,hA,hAeq,hP⟩ := branchVelocity_finite_meromorphic_primitive b p v hp i u hu hu₀
  obtain ⟨c,hc⟩ := eventually_eq_add_const_of_same_punctured_derivative P U _ hP hU
  let T := branchParameter b p i
  have hT : AnalyticAt ℂ T 0 := analyticAt_const.add (analyticAt_id.pow _)
  have hT₀ : T 0 = p i := by
    change p i+(0:ℂ)^ramificationIndex b i = p i
    rw [zero_pow (by have := ramificationIndex_ge_two b i; omega),add_zero]
  have hUT : AnalyticAt ℂ (u ∘ T) 0 := (show AnalyticAt ℂ u (T 0) from hT₀.symm ▸ hu).comp hT
  let A' (s : ℂ) := A s + (s*u (T s))*c
  refine ⟨A',hA.add ((analyticAt_id.mul hUT).mul analyticAt_const),?_⟩
  filter_upwards [hAeq,hc] with s ha hc
  change A s + (s*u (T s))*c = (s*u (T s))*U s
  rw [ha,hc,mul_add]

/-- The supplied primitive extends analytically at infinity. -/
theorem infinity_velocity_primitive_extends (b : CoverType) (p v : IncidenceIndex → ℂ)
    (u : ℂ → ℂ) (hu : AnalyticAt ℂ u 0) (hu₀ : u 0 ≠ 0) (U : ℂ → ℂ)
    (hU : ∀ᶠ s in 𝓝[≠] (0:ℂ), HasDerivAt U
      (infinityDifferentialCoefficient 1 (periodVelocityPolynomial b p v)
        (markedDivisorPolynomial p) u s) s) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ U =ᶠ[𝓝[≠] (0:ℂ)] A := by
  obtain ⟨P,hP,hD⟩ := branchVelocity_infinity_analytic_primitive b p v u hu hu₀
  obtain ⟨c,hc⟩ := eventually_eq_add_const_of_same_punctured_derivative P U _ hD hU
  exact ⟨fun z => P z+c,hP.add analyticAt_const,hc⟩

#print axioms finite_branch_velocity_primitive_extends_after_multiplying
#print axioms infinity_velocity_primitive_extends

end

end Mumford.CyclicPeriodField
