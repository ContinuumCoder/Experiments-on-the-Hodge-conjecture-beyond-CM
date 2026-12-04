import Mumford.CyclicPeriodBranchCharts

/-! The reciprocal chart and regularity of the displayed eigendifferentials
at infinity. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option maxRecDepth 4096

private def reciprocalProduct (q : Fin 4 → ℂ) : ℂ[X] :=
  ∏ i : Fin 4, (1 - C (q i) * X)

private theorem reciprocalProduct_eval_zero (q : Fin 4 → ℂ) : (reciprocalProduct q).eval 0 = 1 := by
  change (evalRingHom 0) (reciprocalProduct q) = 1
  rw [reciprocalProduct,map_prod]
  simp [coe_evalRingHom]

private theorem reciprocalProduct_eval (q : Fin 4 → ℂ) (s : ℂ) (hs : s ≠ 0) :
    (evalRingHom s⁻¹) (∏ i : Fin 4, (X - C (q i))) = (reciprocalProduct q).eval s / s^4 := by
  change (evalRingHom s⁻¹) (∏ i : Fin 4, (X - C (q i))) =
    (evalRingHom s) (reciprocalProduct q) / s^4
  simp only [reciprocalProduct,map_prod,map_sub,map_one,map_mul,coe_evalRingHom,eval_C,eval_X]
  have h (i : Fin 4) : s⁻¹ - q i = (1 - q i * s) / s := by field_simp [hs]
  simp only [h,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- At infinity the cyclic equation and the regular eigendifferential
formulas are realized in the explicit parameter (s=1/t). -/
theorem exists_infinity_parametrization (b : CoverType) (p : IncidenceIndex → ℂ) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      (∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s / s^2) ^ b.coverDegree = (coverBranchPolynomial b p).eval s⁻¹) ∧
      (∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧
        f =ᶠ[𝓝[≠] (0 : ℂ)] fun s => -(s ^ 2)⁻¹ / (u s / s^2)) ∧
      ∀ j : Fin 5, ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧
        f =ᶠ[𝓝[≠] (0 : ℂ)] fun s =>
          (oppositeNumerator b p j).eval s⁻¹ * (-(s ^ 2)⁻¹) / (u s / s^2) ^ (b.coverDegree - 1) := by
  let P := reciprocalProduct (p ∘ Sum.inl)
  let Q := reciprocalProduct (p ∘ Sum.inr)
  let F := P ^ b.firstExponent * Q
  have hF : F.eval 0 ≠ 0 := by simp [F,P,Q,eval_mul,eval_pow,reciprocalProduct_eval_zero]
  obtain ⟨u,hu,hu₀,hEq⟩ := exists_analytic_nth_root_at (fun s => F.eval s) 0 b.coverDegree
    (polynomial_eval_analyticAt F 0) hF (Nat.pos_of_ne_zero b.coverDegree_ne_zero)
  have hs : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 := self_mem_nhdsWithin
  have hU : ∀ᶠ s in 𝓝[≠] (0 : ℂ), u s ≠ 0 := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    exact hu.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hu₀)
  have hPu (s : ℂ) (hs : s ≠ 0) : (firstBranchPolynomial p).eval s⁻¹ = P.eval s / s^4 :=
    reciprocalProduct_eval (p ∘ Sum.inl) s hs
  have hQu (s : ℂ) (hs : s ≠ 0) : (lastBranchPolynomial p).eval s⁻¹ = Q.eval s / s^4 :=
    reciprocalProduct_eval (p ∘ Sum.inr) s hs
  refine ⟨u,hu,hu₀,?_,?_,?_⟩
  · filter_upwards [hs,hEq.filter_mono nhdsWithin_le_nhds] with s hs hEq
    have he : (coverBranchPolynomial b p).eval s⁻¹ = (P.eval s / s^4) ^ b.firstExponent * (Q.eval s / s^4) := by
      rw [coverBranchPolynomial,eval_mul,eval_pow,hPu _ hs,hQu _ hs]
    have heF : F.eval s = P.eval s ^ b.firstExponent * Q.eval s := by simp [F,eval_mul,eval_pow]
    change (u s / s^2) ^ b.coverDegree = (coverBranchPolynomial b p).eval s⁻¹
    rw [div_pow,hEq,heF,he,div_pow,div_mul_div_comm,← pow_mul s 2,← pow_mul s 4,← pow_add]
    have h : 2 * b.coverDegree = 4 * b.firstExponent + 4 := by cases b <;> decide
    rw [h]
  · refine ⟨fun s => -(u s)⁻¹, (hu.inv hu₀).neg,?_⟩
    filter_upwards [hs,hU] with s hS hU
    field_simp [hS,hU]
  · intro j
    let f (s : ℂ) := -(s ^ (4-(j:ℕ)) * (P.eval s) ^ (b.firstExponent - 1) / (u s) ^ (b.coverDegree - 1))
    have hf : AnalyticAt ℂ f 0 :=
      (((analyticAt_id.pow _).mul ((polynomial_eval_analyticAt P 0).pow _)).div
        (hu.pow _) (pow_ne_zero _ hu₀)).neg
    refine ⟨f,hf,?_⟩
    filter_upwards [hs,hU] with s hS hU
    dsimp only [f]
    rw [oppositeNumerator,eval_mul,eval_pow,eval_X,eval_pow,hPu _ hS]
    cases b <;> fin_cases j <;> norm_num [CoverType.firstExponent,CoverType.coverDegree] <;>
      field_simp [hS,hU] <;> ring

#print axioms exists_infinity_parametrization

end

end Mumford.CyclicPeriodField
