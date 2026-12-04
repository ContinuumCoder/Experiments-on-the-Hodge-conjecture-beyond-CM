import Mumford.CyclicPeriodCompactChartDomains
import Mumford.CyclicPeriodPrimitiveExtension

/-! Apply the finite and reciprocal extension arguments to the actual
geometric period primitive, with its original holomorphic-line term. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology Set Metric

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

def analyticVelocityCoefficient (b : CoverType) (p v : IncidenceIndex → ℂ) (c t : ℂ) : ℂ :=
  (periodVelocityPolynomial b p v).eval t / (markedDivisorPolynomial p).eval t - c

abbrev HasAnalyticVelocityPrimitive (b : CoverType) (p v : IncidenceIndex → ℂ) (c : ℂ)
    (U : unbranchedCover b p → ℂ) : Prop :=
  ∀ D : UnbranchedAnalyticDisk b p, ∃ G : ℂ → ℂ,
    ∀ t, ∀ ht : t ∈ Metric.ball D.center D.radius,
      U (D.point t ht) = G t ∧ HasDerivAt G (analyticVelocityCoefficient b p v c t / D.root t) t

private theorem exists_primitive_of_analytic_coefficient (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ ∀ᶠ s in 𝓝[≠] (0:ℂ), HasDerivAt A (f s) s := by
  let H (s : ℂ) := s^2 * f s
  have hH : AnalyticAt ℂ H 0 := (analyticAt_id.pow 2).mul hf
  have hH' : HasDerivAt H 0 0 := by
    simpa [H,Pi.mul_def] using! (hasDerivAt_pow 2 (0:ℂ)).mul hf.differentiableAt.hasDerivAt
  obtain ⟨A,hA,hD⟩ := exists_primitive_of_double_pole_zero_residue H hH hH'
  have hS : ∀ᶠ s in 𝓝[≠] (0:ℂ), s ≠ 0 := self_mem_nhdsWithin
  refine ⟨A,hA,?_⟩
  filter_upwards [hS,hD] with s hs hd
  simpa [H,mul_div_cancel_left₀ _ (pow_ne_zero 2 hs)] using hd

/-- The descended numerator has a holomorphic extension after passage
to each actual finite ramification coordinate. -/
theorem geometric_primitive_finite_pullback_extends (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (v : IncidenceIndex → ℂ) (c : ℂ)
    (U : unbranchedCover b p → ℂ) (hU : HasAnalyticVelocityPrimitive b p v c U)
    (h : ℂ → ℂ) (hh : ∀ x : unbranchedCover b p, h x.val.1 = x.val.2*U x)
    (i : IncidenceIndex) : ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧
      A =ᶠ[𝓝[≠] (0:ℂ)] fun s => h (branchParameter b p i s) := by
  let T := branchParameter b p i
  let m := ramificationIndex b i
  have hm : 2 ≤ m := ramificationIndex_ge_two b i
  obtain ⟨u,hu,hu₀,hValid⟩ := exists_finite_primitive_chart b p hp i
  let y (s : ℂ) := s*u (T s)
  let G := primitiveAlong b p U T y
  have hT : AnalyticAt ℂ T 0 := analyticAt_const.add (analyticAt_id.pow _)
  have hT₀ : T 0 = p i := branchParameter_at_zero b p i
  have hUT : AnalyticAt ℂ (u ∘ T) 0 := (show AnalyticAt ℂ u (T 0) from hT₀.symm ▸ hu).comp hT
  have hUT₀ : (u ∘ T) 0 ≠ 0 := by change u (T 0) ≠ 0; rwa [hT₀]
  have hY : AnalyticAt ℂ y 0 := analyticAt_id.mul hUT
  let f (s : ℂ) := c*((m:ℂ)*s^(m-2)/u (T s))
  have hf : AnalyticAt ℂ f 0 := analyticAt_const.mul
    ((analyticAt_const.mul (analyticAt_id.pow (m-2))).div hUT hUT₀)
  obtain ⟨K,hK,hKD⟩ := exists_primitive_of_analytic_coefficient f hf
  have hYD : ∀ᶠ s in 𝓝[≠] (0:ℂ), AnalyticAt ℂ y s :=
    hY.eventually_analyticAt.filter_mono nhdsWithin_le_nhds
  have hVO := eventually_nhds_of_eventually_punctured_nhds hValid
  have hAway : ∀ᶠ s in 𝓝[≠] (0:ℂ), s ≠ 0 := self_mem_nhdsWithin
  have hUnit : ∀ᶠ s in 𝓝[≠] (0:ℂ), u (T s) ≠ 0 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (hUT.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hUT₀))
  have hD : ∀ᶠ s in 𝓝[≠] (0:ℂ), HasDerivAt (G+K)
      (finiteBranchDifferentialCoefficient (p i) m 1 (periodVelocityPolynomial b p v)
        (markedDivisorPolynomial p) (u ∘ T) s) s := by
    filter_upwards [hAway,hUnit,hYD,hVO,hKD] with s hs hUnit hYS hVS hKS
    let τ := (m:ℂ)*s^(m-1)
    have hTG : HasDerivAt T τ s := branchParameter_hasDerivAt b p i s
    have hGS := hasDerivAt_primitiveAlong b p (analyticVelocityCoefficient b p v c) U hU T y s τ hTG
      hYS.continuousAt hVS
    have he : f s = (c / y s)*τ := by
      have hPow : s^(m-1) = s^(m-2)*s := by rw [←pow_succ]; congr 1; omega
      change c*((m:ℂ)*s^(m-2)/u (T s)) = (c/(s*u (T s)))*((m:ℂ)*s^(m-1))
      rw [hPow]
      field_simp [hs,hUnit]
    rw [he] at hKS
    have hSum := hGS.add hKS
    convert hSum using 1
    change (periodVelocityPolynomial b p v).eval (T s) * τ /
        ((markedDivisorPolynomial p).eval (T s) * (y s)^1) =
      (analyticVelocityCoefficient b p v c (T s)/y s)*τ + (c/y s)*τ
    simp only [analyticVelocityCoefficient,pow_one,div_eq_mul_inv,mul_inv_rev]
    ring
  obtain ⟨A,hA,hAeq⟩ := finite_branch_velocity_primitive_extends_after_multiplying b p v hp i u hu hu₀ (G+K) hD
  refine ⟨A-y*K,hA.sub (hY.mul hK),?_⟩
  filter_upwards [hAeq,hValid] with s ha hv
  change A s - y s*K s = h (T s)
  rw [ha]
  change y s*(G s+K s)-y s*K s = h (T s)
  rw [mul_add,add_sub_cancel_right]
  have hz : h (T s) = y s*U ⟨(T s,y s),hv⟩ := hh ⟨(T s,y s),hv⟩
  rw [hz]
  exact congrArg (y s * ·) (primitiveAlong_value b p U T y s hv)

/-- In the reciprocal chart, the descended numerator has order at least
minus two. The extension is obtained on the actual covering chart. -/
theorem geometric_primitive_reciprocal_extends (b : CoverType) (p v : IncidenceIndex → ℂ) (c : ℂ)
    (U : unbranchedCover b p → ℂ) (hU : HasAnalyticVelocityPrimitive b p v c U)
    (h : ℂ → ℂ) (hh : ∀ x : unbranchedCover b p, h x.val.1 = x.val.2*U x) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ A =ᶠ[𝓝[≠] (0:ℂ)] fun s => s^2*h s⁻¹ := by
  obtain ⟨u,hu,hu₀,hValid⟩ := exists_reciprocal_primitive_chart b p
  let y (s : ℂ) := u s / s^2
  let T (s : ℂ) := s⁻¹
  let G := primitiveAlong b p U T y
  let f (s : ℂ) := -c/u s
  have hf : AnalyticAt ℂ f 0 := analyticAt_const.div hu hu₀
  obtain ⟨K,hK,hKD⟩ := exists_primitive_of_analytic_coefficient f hf
  have hUA : ∀ᶠ s in 𝓝[≠] (0:ℂ), AnalyticAt ℂ u s :=
    hu.eventually_analyticAt.filter_mono nhdsWithin_le_nhds
  have hVO := eventually_nhds_of_eventually_punctured_nhds hValid
  have hAway : ∀ᶠ s in 𝓝[≠] (0:ℂ), s ≠ 0 := self_mem_nhdsWithin
  have hUnit : ∀ᶠ s in 𝓝[≠] (0:ℂ), u s ≠ 0 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (hu.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hu₀))
  have hD : ∀ᶠ s in 𝓝[≠] (0:ℂ), HasDerivAt (G+K)
      (infinityDifferentialCoefficient 1 (periodVelocityPolynomial b p v) (markedDivisorPolynomial p) u s) s := by
    filter_upwards [hAway,hUnit,hUA,hVO,hKD] with s hs hUnit hUS hVS hKS
    let τ := -1/s^2
    have hTG : HasDerivAt T τ s := by
      change HasDerivAt (fun z : ℂ => z⁻¹) (-1/s^2) s
      simpa only [Pi.inv_apply,id_eq] using! (hasDerivAt_id s).inv hs
    have hYS : ContinuousAt y s := hUS.continuousAt.div (continuousAt_id.pow 2) (pow_ne_zero _ hs)
    have hGS := hasDerivAt_primitiveAlong b p (analyticVelocityCoefficient b p v c) U hU T y s τ hTG hYS hVS
    have he : f s = (c/y s)*τ := by dsimp only [f,y,τ]; field_simp [hs,hUnit]
    rw [he] at hKS
    have hSum := hGS.add hKS
    convert hSum using 1
    simp only [infinityDifferentialCoefficient,analyticVelocityCoefficient,T,y,τ,pow_one,
      div_eq_mul_inv,mul_inv_rev,inv_pow,inv_inv]
    ring
  obtain ⟨A,hA,hAEq⟩ := infinity_velocity_primitive_extends b p v u hu hu₀ (G+K) hD
  refine ⟨u*(A-K),hu.mul (hA.sub hK),?_⟩
  filter_upwards [hAway,hAEq,hValid] with s hs ha hv
  change u s*(A s-K s) = s^2*h (T s)
  change G s+K s = A s at ha
  rw [←ha,add_sub_cancel_right]
  have hz : h (T s) = y s*U ⟨(T s,y s),hv⟩ := hh ⟨(T s,y s),hv⟩
  rw [hz]
  dsimp only [G]
  rw [primitiveAlong_value b p U T y s hv]
  dsimp only [y]
  field_simp [hs]

#print axioms geometric_primitive_finite_pullback_extends
#print axioms geometric_primitive_reciprocal_extends

end

end Mumford.CyclicPeriodField
