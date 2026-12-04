import Mumford.CyclicPeriodPrimitiveAlongCharts
import Mumford.CyclicPeriodInfinityChart

/-! Actual finite and infinite charts take their punctured neighborhoods
into the unbranched covering used to construct the primitive. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology Set Metric

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem eventually_nhds_of_eventually_punctured_nhds {P : ℂ → Prop}
    (hP : ∀ᶠ s in 𝓝[≠] (0:ℂ), P s) :
    ∀ᶠ s in 𝓝[≠] (0:ℂ), ∀ᶠ z in 𝓝 s, P z := by
  rw [eventually_nhdsWithin_iff] at hP
  obtain ⟨r,hr,hBall⟩ := Metric.eventually_nhds_iff.mp hP
  have hB : ∀ᶠ s in 𝓝[≠] (0:ℂ), s ∈ Metric.ball (0:ℂ) r :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hr)
  have hS : ∀ᶠ s in 𝓝[≠] (0:ℂ), s ∉ ({0} : Set ℂ) := self_mem_nhdsWithin
  filter_upwards [hB,hS] with s hs hne
  have hOpen : IsOpen (Metric.ball (0:ℂ) r \ ({0} : Set ℂ)) := Metric.isOpen_ball.sdiff isClosed_singleton
  exact Filter.Eventually.mono (hOpen.mem_nhds ⟨hs,hne⟩)
    (fun z hz => hBall (Metric.mem_ball.mp hz.1) hz.2)

theorem branchParameter_at_zero (b : CoverType) (p : IncidenceIndex → ℂ) (i : IncidenceIndex) :
    branchParameter b p i 0 = p i := by
  change p i + (0:ℂ)^ramificationIndex b i = p i
  rw [zero_pow (by have := ramificationIndex_ge_two b i; omega),add_zero]

theorem exists_finite_primitive_chart (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (i : IncidenceIndex) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u (p i) ∧ u (p i) ≠ 0 ∧
      ∀ᶠ s in 𝓝[≠] (0:ℂ),
        branchParameter b p i s ∉ Set.range p ∧
        (s*u (branchParameter b p i s))^b.coverDegree = (coverBranchPolynomial b p).eval (branchParameter b p i s) := by
  let T := branchParameter b p i
  let m := ramificationIndex b i
  have hT : AnalyticAt ℂ T 0 := analyticAt_const.add (analyticAt_id.pow _)
  have hT₀ : T 0 = p i := branchParameter_at_zero b p i
  obtain ⟨u,hu,hu₀,hU⟩ := exists_analytic_nth_root_at
    (fun t => (localCoverFactor b p i).eval t) (p i) b.coverDegree
    (polynomial_eval_analyticAt _ _) (localCoverFactor_eval_ne_zero b p hp i)
    (Nat.pos_of_ne_zero b.coverDegree_ne_zero)
  have hTend : Tendsto T (𝓝 (0:ℂ)) (𝓝 (p i)) := by rw [←hT₀]; exact hT.continuousAt
  have hU' : ∀ᶠ s in 𝓝 (0:ℂ), (u (T s))^b.coverDegree = (localCoverFactor b p i).eval (T s) :=
    hTend.eventually hU
  have hX : ∀ᶠ s in 𝓝 (0:ℂ), T s ∉ (Set.range p \ {p i}) := by
    have hClosed : IsClosed (Set.range p \ {p i}) := (Set.finite_range p).sdiff.isClosed
    exact hTend.eventually (hClosed.isOpen_compl.mem_nhds (by simp))
  refine ⟨u,hu,hu₀,?_⟩
  have hS : ∀ᶠ s in 𝓝[≠] (0:ℂ), s ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hS,hU'.filter_mono nhdsWithin_le_nhds,hX.filter_mono nhdsWithin_le_nhds] with s hs hR hX
  have hZ : T s-p i = s^m := by change p i+s^m-p i = _; ring
  refine ⟨?_,?_⟩
  · intro h
    have hEq : T s = p i := by
      by_contra e
      exact hX ⟨h,fun hh => e (Set.mem_singleton_iff.mp hh)⟩
    exact pow_ne_zero _ hs (hZ.symm.trans (sub_eq_zero.mpr hEq))
  · change (s*u (T s))^b.coverDegree = (coverBranchPolynomial b p).eval (T s)
    rw [mul_pow,hR,coverBranchPolynomial_at_branch b p i,eval_mul,eval_pow,eval_sub,eval_X,eval_C,hZ,←pow_mul]
    have he : m*branchExponent b i = b.coverDegree := index_mul_branchExponent b i
    rw [he]

theorem exists_reciprocal_primitive_chart (b : CoverType) (p : IncidenceIndex → ℂ) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝[≠] (0:ℂ), s⁻¹ ∉ Set.range p ∧
        (u s / s^2)^b.coverDegree = (coverBranchPolynomial b p).eval s⁻¹ := by
  obtain ⟨u,hu,hu₀,hEq,_⟩ := exists_infinity_parametrization b p
  let S := Set.range (fun i => (p i)⁻¹) \ ({0} : Set ℂ)
  have hS : IsClosed S := (Set.finite_range _).sdiff.isClosed
  have h₀ : (0:ℂ) ∉ S := by simp [S]
  have hAvoid : ∀ᶠ s in 𝓝[≠] (0:ℂ), s ∉ S :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (hS.isOpen_compl.mem_nhds h₀)
  have hN : ∀ᶠ s in 𝓝[≠] (0:ℂ), s ≠ 0 := self_mem_nhdsWithin
  refine ⟨u,hu,hu₀,?_⟩
  filter_upwards [hN,hEq,hAvoid] with s hs he ha
  refine ⟨?_,he⟩
  rintro ⟨i,hi⟩
  have hh : (p i)⁻¹ = s := by rw [hi,inv_inv]
  exact ha ⟨⟨i,hh⟩,fun h => hs (Set.mem_singleton_iff.mp h)⟩

#print axioms exists_finite_primitive_chart
#print axioms exists_reciprocal_primitive_chart

end

end Mumford.CyclicPeriodField
