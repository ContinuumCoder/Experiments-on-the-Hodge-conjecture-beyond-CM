import Mumford.CyclicPeriodResidueLocal

/-! The local transition under a moving branch point gives the simple
residue used by the infinitesimal period pairing. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private theorem exists_analytic_root_with_initial_value (f : ℂ → ℂ) (n : ℕ) (s : ℂ)
    (hf : AnalyticAt ℂ f 0) (hs : s ≠ 0) (hn : 0 < n) (he : s^n = f 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 = s ∧ ∀ᶠ x in 𝓝 (0 : ℂ), u x ^ n = f x := by
  have hF : f 0 ≠ 0 := by rw [← he]; exact pow_ne_zero _ hs
  obtain ⟨u,hu,hu₀,hEq⟩ := exists_analytic_nth_root_at f 0 n hf hF hn
  have hEq₀ := hEq.self_of_nhds
  let v (x : ℂ) := (s / u 0) * u x
  have hV : AnalyticAt ℂ v 0 := analyticAt_const.mul hu
  refine ⟨v,hV,div_mul_cancel₀ _ hu₀,?_⟩
  filter_upwards [hEq] with x hx
  change ((s / u 0) * u x) ^ n = f x
  rw [mul_pow,div_pow,he,hEq₀,div_self hF,one_mul,hx]

/-- The inverse transition between the fixed base coordinate and the
moving ramification coordinate has the indicated infinitesimal velocity. -/
theorem exists_movingBranchTransition (b : CoverType) (p : IncidenceIndex → ℂ) (i : IncidenceIndex)
    (s v : ℂ) (hs : s ≠ 0) :
    let m := ramificationIndex b i
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 = s ∧
      (∀ᶠ e in 𝓝 (0 : ℂ), p i + e * v + u e ^ m = p i + s ^ m) ∧
      HasDerivAt u (-v / ((m : ℂ) * s ^ (m-1))) 0 := by
  let m := ramificationIndex b i
  have hm : 0 < m := lt_of_lt_of_le (by decide) (ramificationIndex_ge_two b i)
  let f (e : ℂ) := s^m - e*v
  have hf : AnalyticAt ℂ f 0 := analyticAt_const.sub (analyticAt_id.mul analyticAt_const)
  obtain ⟨u,hu,hu₀,hEq⟩ := exists_analytic_root_with_initial_value f m s hf hs hm (by simp [f])
  refine ⟨u,hu,hu₀,?_,?_⟩
  · filter_upwards [hEq] with e he
    change p i + e*v + u e^m = p i + s^m
    rw [he]
    dsimp [f]
    ring
  · have hd : HasDerivAt f (-v) 0 := by
      simpa only [one_mul,id_eq] using (((hasDerivAt_id (0:ℂ)).mul_const v).const_sub (s^m))
    have hD := hu.differentiableAt.hasDerivAt
    have hEq' : (fun e => u e ^ m) =ᶠ[𝓝 (0 : ℂ)] f := hEq
    have hP := (hD.pow m).congr_of_eventuallyEq hEq'.symm
    have h := hP.unique hd
    rw [hu₀] at h
    have hM : ((m:ℂ)*s^(m-1)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)) (pow_ne_zero _ hs)
    have he : deriv u 0 = -v / ((m:ℂ)*s^(m-1)) :=
      (eq_div_iff hM).mpr (by simpa only [mul_assoc,mul_comm (deriv u 0)] using h)
    rw [he] at hD
    exact hD

/-- Contraction of the descended quadratic differential with the negative
of the inverse-transition velocity, the branch-to-fixed Čech convention. -/
theorem movingBranchOverlap_residue (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (i : IncidenceIndex) (F : ℂ[X]) (v : ℂ) :
    let T := branchParameter b p i
    let m := ramificationIndex b i
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧
      u 0 = (m : ℂ) * v * (F.eval (p i) / (markedDivisorPolynomial p).derivative.eval (p i)) ∧
      u =ᶠ[𝓝[≠] (0 : ℂ)] fun s =>
        s * (((m : ℂ) * s ^ (m-1)) * v * (F.eval (T s) / (markedDivisorPolynomial p).eval (T s))) := by
  let T := branchParameter b p i
  let m := ramificationIndex b i
  let D := markedDivisorComplement p i
  have hm : 0 < m := lt_of_lt_of_le (by decide) (ramificationIndex_ge_two b i)
  have hT : AnalyticAt ℂ T 0 := analyticAt_const.add (analyticAt_id.pow _)
  have hT₀ : T 0 = p i := by
    change p i + (0:ℂ)^m = p i
    rw [zero_pow (Nat.ne_of_gt hm),add_zero]
  have hD' : D.eval (p i) ≠ 0 :=
    (markedDivisorDerivative_eval p i) ▸ markedDivisorDerivative_ne_zero p hp i
  have hD₀ : D.eval (T 0) ≠ 0 := by rw [hT₀]; exact hD'
  have hA : AnalyticAt ℂ (fun s => D.eval (T s)) 0 := (polynomial_eval_analyticAt D _).comp hT
  let u (s : ℂ) := (m : ℂ) * v * (F.eval (T s) / D.eval (T s))
  have hU : AnalyticAt ℂ u 0 :=
    analyticAt_const.mul (((polynomial_eval_analyticAt F _).comp hT).div hA hD₀)
  refine ⟨u,hU,?_,?_⟩
  · change (m:ℂ)*v*(F.eval (T 0) / D.eval (T 0)) = _
    rw [hT₀,markedDivisorDerivative_eval]
  · have hS : ∀ᶠ s in 𝓝[≠] (0:ℂ), s ≠ 0 := self_mem_nhdsWithin
    have hC : ∀ᶠ s in 𝓝[≠] (0:ℂ), D.eval (T s) ≠ 0 := by
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      exact hA.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hD₀)
    filter_upwards [hS,hC] with s hs hc
    change u s = s * ((m:ℂ) * s^(m-1) * v * (F.eval (T s) / (markedDivisorPolynomial p).eval (T s)))
    have he : T s - p i = s ^ m := by
      change p i + s^m - p i = s^m
      ring
    rw [markedDivisorPolynomial_factor p i,eval_mul,eval_sub,eval_X,eval_C,he]
    change (m:ℂ)*v*(F.eval (T s)/D.eval (T s)) =
      s * ((m:ℂ) * s^(m-1) * v * (F.eval (T s)/(s^m * D.eval (T s))))
    have h : s * s^(m-1) = s^m := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ m)]
    field_simp [pow_ne_zero m hs,hc]
    linear_combination (m:ℂ) * v * F.eval (T s) * (h.symm)

theorem degree_normalizedBranchResidue (b : CoverType) (i : IncidenceIndex) (v r : ℂ) :
    ((branchExponent b i : ℂ) * (ramificationIndex b i : ℂ) * v * r) / (b.coverDegree : ℂ) = v*r := by
  have h : (branchExponent b i : ℂ) * (ramificationIndex b i : ℂ) = (b.coverDegree : ℂ) := by
    exact_mod_cast (mul_comm _ _).trans (index_mul_branchExponent b i)
  rw [h]
  field_simp [Nat.cast_ne_zero.mpr b.coverDegree_ne_zero]

/-- On the punctured chart the coefficient obtained by differentiating the
actual inverse transition contracts with the pullback by two factors of (dt). -/
theorem movingBranchTransition_contraction (b : CoverType) (p : IncidenceIndex → ℂ)
    (i : IncidenceIndex) (s v q : ℂ) (hs : s ≠ 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 = s ∧
      (∀ᶠ e in 𝓝 (0 : ℂ), p i + e*v + u e ^ ramificationIndex b i =
        p i + s ^ ramificationIndex b i) ∧
      -(deriv u 0) * (deriv (branchParameter b p i) s)^2 * q =
        (deriv (branchParameter b p i) s) * v * q := by
  obtain ⟨u,hu,hu₀,hE,hD⟩ := exists_movingBranchTransition b p i s v hs
  refine ⟨u,hu,hu₀,hE,?_⟩
  rw [hD.deriv,(branchParameter_hasDerivAt b p i s).deriv]
  have hM : ((ramificationIndex b i : ℂ) * s ^ (ramificationIndex b i - 1)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by have := ramificationIndex_ge_two b i; omega))
      (pow_ne_zero _ hs)
  field_simp

#print axioms exists_movingBranchTransition
#print axioms movingBranchOverlap_residue
#print axioms degree_normalizedBranchResidue
#print axioms movingBranchTransition_contraction

end

end Mumford.CyclicPeriodField
