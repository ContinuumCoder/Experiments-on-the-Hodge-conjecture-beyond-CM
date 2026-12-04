import Mumford.CyclicPeriodCompactChartDomains
import Mumford.CyclicPeriodLocalPrimitive
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The unperturbed holomorphic eigenform has local primitives across
the missing finite and reciprocal points of the compact curve. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology Set Metric MeasureTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The ordinary first eigenform has a holomorphic primitive in the
genuine ramification chart at each finite branch. -/
theorem finite_firstEigenform_primitive (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (i : IncidenceIndex) :
    ∃ u A : ℂ → ℂ, AnalyticAt ℂ u (p i) ∧ u (p i) ≠ 0 ∧ AnalyticAt ℂ A 0 ∧
      ∀ᶠ s in 𝓝[≠] (0:ℂ),
        let T := branchParameter b p i s
        let Y := s * u T
        T ∉ range p ∧ Y ^ b.coverDegree = (coverBranchPolynomial b p).eval T ∧
          HasDerivAt A (((ramificationIndex b i : ℂ) * s ^ (ramificationIndex b i - 1)) / Y) s := by
  let T := branchParameter b p i
  let m := ramificationIndex b i
  obtain ⟨u,hu,hu₀,hValid⟩ := exists_finite_primitive_chart b p hp i
  have hT : AnalyticAt ℂ T 0 := analyticAt_const.add (analyticAt_id.pow _)
  have hT₀ : T 0 = p i := branchParameter_at_zero b p i
  have hUT : AnalyticAt ℂ (u ∘ T) 0 := (show AnalyticAt ℂ u (T 0) from hT₀.symm ▸ hu).comp hT
  have hUT₀ : u (T 0) ≠ 0 := by rwa [hT₀]
  let f (s : ℂ) := (m:ℂ) * s^(m-2) / u (T s)
  have hf : AnalyticAt ℂ f 0 := (analyticAt_const.mul (analyticAt_id.pow _)).div hUT hUT₀
  obtain ⟨A,hA,hD⟩ := exists_analytic_primitive_at_zero f hf
  refine ⟨u,A,hu,hu₀,hA,?_⟩
  have hAway : ∀ᶠ s in 𝓝[≠] (0:ℂ), s ≠ 0 := self_mem_nhdsWithin
  have hUnit : ∀ᶠ s in 𝓝[≠] (0:ℂ), u (T s) ≠ 0 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (hUT.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hUT₀))
  filter_upwards [hAway,hUnit,hValid,hD.filter_mono nhdsWithin_le_nhds] with s hs hU hv hd
  refine ⟨hv.1,hv.2,?_⟩
  change HasDerivAt A ((m:ℂ)*s^(m-1)/(s*u (T s))) s
  have he : s^(m-1) = s^(m-2)*s := by rw [← pow_succ]; congr 1; have := ramificationIndex_ge_two b i; omega
  have hc : (m:ℂ)*s^(m-1)/(s*u (T s)) = f s := by
    rw [he]
    dsimp only [f]
    field_simp [hs,hU]
  rwa [hc]

/-- The same eigenform has a holomorphic primitive in an actual
reciprocal chart, including at the point at infinity. -/
theorem infinity_firstEigenform_primitive (b : CoverType) (p : IncidenceIndex → ℂ) :
    ∃ u A : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ AnalyticAt ℂ A 0 ∧
      ∀ᶠ s in 𝓝[≠] (0:ℂ),
        let Y := u s / s^2
        s⁻¹ ∉ range p ∧ Y ^ b.coverDegree = (coverBranchPolynomial b p).eval s⁻¹ ∧
          HasDerivAt A ((-1/s^2) / Y) s := by
  obtain ⟨u,hu,hu₀,hValid⟩ := exists_reciprocal_primitive_chart b p
  let f (s : ℂ) := -1 / u s
  have hf : AnalyticAt ℂ f 0 := analyticAt_const.div hu hu₀
  obtain ⟨A,hA,hD⟩ := exists_analytic_primitive_at_zero f hf
  refine ⟨u,A,hu,hu₀,hA,?_⟩
  have hAway : ∀ᶠ s in 𝓝[≠] (0:ℂ), s ≠ 0 := self_mem_nhdsWithin
  have hUnit : ∀ᶠ s in 𝓝[≠] (0:ℂ), u s ≠ 0 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (hu.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hu₀))
  filter_upwards [hAway,hUnit,hValid,hD.filter_mono nhdsWithin_le_nhds] with s hs hU hv hd
  refine ⟨hv.1,hv.2,?_⟩
  have he : (-1/s^2) / (u s / s^2) = f s := by dsimp [f]; field_simp [hs,hU]
  rwa [he]

/-- An integral around a closed path vanishes wherever the actual
chart coefficient has a primitive. This applies to the missing-point disks. -/
theorem chartLoopIntegral_eq_zero (A f : ℂ → ℂ) (V : Set ℂ) (s : ℝ → ℂ)
    (hA : ∀ x ∈ V, HasDerivAt A (f x) x) (hs : MapsTo s (uIcc (0:ℝ) 1) V)
    (hDiff : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt s (deriv s t) t)
    (hint : IntervalIntegrable (fun t => deriv s t * f (s t)) volume 0 1) (hClose : s 1 = s 0) :
    (∫ t in (0:ℝ)..1, deriv s t * f (s t)) = 0 := by
  have h (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt (A ∘ s) (deriv s t * f (s t)) t :=
    (hA _ (hs ht)).scomp t (hDiff t ht)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hint,Function.comp_apply,Function.comp_apply,hClose,sub_self]

#print axioms finite_firstEigenform_primitive
#print axioms infinity_firstEigenform_primitive
#print axioms chartLoopIntegral_eq_zero

end

end Mumford.CyclicPeriodField
