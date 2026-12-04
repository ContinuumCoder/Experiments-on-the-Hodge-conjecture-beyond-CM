import Mumford.CyclicPeriodInfinityOrders
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Combine the finite and infinity orders to exhaust the allowed
rational function coefficients in the two primitive characters. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

private theorem denom_eq_one_of_rootMultiplicities_le (f : RatFunc ℂ) (hf : f ≠ 0)
    (h : ∀ a : ℂ, f.denom.rootMultiplicity a ≤ f.num.rootMultiplicity a) : f.denom = 1 := by
  by_contra hn
  have hD := RatFunc.denom_ne_zero f
  have hA := RatFunc.num_ne_zero hf
  have hdeg : f.denom.degree ≠ 0 := by
    rw [degree_eq_natDegree hD]
    exact fun e => hn ((RatFunc.monic_denom f).natDegree_eq_zero.mp (WithBot.coe_eq_coe.mp e))
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root f.denom hdeg
  have hAroot : IsRoot f.num a := (rootMultiplicity_pos hA).mp
    (lt_of_lt_of_le ((rootMultiplicity_pos hD).mpr ha) (h a))
  obtain ⟨x,y,hxy⟩ := RatFunc.isCoprime_num_denom f
  have he := congrArg (Polynomial.eval a) hxy
  rw [eval_add,eval_mul,eval_mul,eval_one,hAroot.eq_zero,ha.eq_zero,mul_zero,mul_zero,zero_add] at he
  exact zero_ne_one he

def oppositeBranchFactor (b : CoverType) (p : IncidenceIndex → ℂ) : ℂ[X] :=
  firstBranchPolynomial p ^ (b.firstExponent - 1)

private theorem oppositeBranchFactor_dvd (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (A : ℂ[X]) (hA : A ≠ 0)
    (h : ∀ i, oppositeBranchExponent b i ≤ A.rootMultiplicity (p i)) :
    oppositeBranchFactor b p ∣ A := by
  cases b
  · simp [oppositeBranchFactor,CoverType.firstExponent]
  · simp only [oppositeBranchFactor,CoverType.firstExponent,Nat.reduceSub,pow_one,firstBranchPolynomial]
    let q (i : Fin 4) := p (.inl i)
    let s (i : Fin 4) : ℂ[X] := X - C (q i)
    have hq : Function.Injective q := fun i j he => Sum.inl_injective (hp he)
    have hs : Pairwise (fun i j : Fin 4 => IsCoprime (s i) (s j)) := pairwise_coprime_X_sub_C hq
    have hd (i : Fin 4) : s i ∣ A := by
      have hM : 1 ≤ A.rootMultiplicity (q i) := h (.inl i)
      have he := (le_rootMultiplicity_iff hA).mp hM
      simpa only [pow_one] using he
    exact Fintype.prod_dvd_of_coprime (s := s) (z := A) hs hd

theorem firstBranchPolynomial_degree (p : IncidenceIndex → ℂ) :
    (firstBranchPolynomial p).natDegree = 4 := by
  rw [firstBranchPolynomial,natDegree_prod_of_monic Finset.univ _ (fun _ _ => monic_X_sub_C _)]
  simp

theorem oppositeBranchFactor_ne_zero (b : CoverType) (p : IncidenceIndex → ℂ) :
    oppositeBranchFactor b p ≠ 0 := by
  exact pow_ne_zero _ (monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)).ne_zero

theorem oppositeBranchFactor_degree (b : CoverType) (p : IncidenceIndex → ℂ) :
    (oppositeBranchFactor b p).natDegree = 4 * (b.firstExponent-1) := by
  rw [oppositeBranchFactor,natDegree_pow,firstBranchPolynomial_degree,mul_comm]

/-- Regularity at the finitely ramified, finite unramified, and infinity
charts, stated for the actual local equations of the cover. -/
def regularCoefficientOnCover (b : CoverType) (p : IncidenceIndex → ℂ) (k : ℕ) (f : RatFunc ℂ) : Prop :=
  (∀ i : IncidenceIndex, ∀ u : ℂ → ℂ,
    AnalyticAt ℂ u 0 → u 0 ≠ 0 →
    (∀ᶠ s in 𝓝 (0 : ℂ), (s * u s) ^ b.coverDegree =
      (coverBranchPolynomial b p).eval (branchParameter b p i s)) →
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      finiteBranchDifferentialCoefficient (p i) (ramificationIndex b i) k f.num f.denom u
        =ᶠ[𝓝[≠] 0] g) ∧
  (∀ a : ℂ, a ∉ Set.range p → ∀ u : ℂ → ℂ,
    AnalyticAt ℂ u 0 → u 0 ≠ 0 →
    (∀ᶠ s in 𝓝 (0 : ℂ), (u s) ^ b.coverDegree = (coverBranchPolynomial b p).eval (a+s)) →
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      (fun s => f.num.eval (a+s) / (f.denom.eval (a+s) * (u s)^k)) =ᶠ[𝓝[≠] 0] g) ∧
  (∀ u : ℂ → ℂ, AnalyticAt ℂ u 0 → u 0 ≠ 0 →
    (∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s / s^2) ^ b.coverDegree = (coverBranchPolynomial b p).eval s⁻¹) →
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ infinityDifferentialCoefficient k f.num f.denom u =ᶠ[𝓝[≠] 0] g)

private theorem exists_finite_unramified_unit (b : CoverType) (p : IncidenceIndex → ℂ)
    (a : ℂ) (ha : a ∉ Set.range p) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), (u s) ^ b.coverDegree = (coverBranchPolynomial b p).eval (a+s) := by
  let T (s : ℂ) := a+s
  have hT : AnalyticAt ℂ T 0 := analyticAt_const.add analyticAt_id
  have hN (j : Fin 4 → IncidenceIndex) : (∏ i : Fin 4, (X - C (p (j i)))).eval a ≠ 0 := by
    change (evalRingHom a) _ ≠ 0
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr (fun i _ => ?_)
    simp only [map_sub,coe_evalRingHom,eval_X,eval_C,sub_ne_zero]
    exact fun he => ha ⟨j i,he.symm⟩
  apply exists_analytic_nth_root_at _ _ _ ((polynomial_eval_analyticAt _ _).comp hT) _
    (Nat.pos_of_ne_zero b.coverDegree_ne_zero)
  change (coverBranchPolynomial b p).eval (a+0) ≠ 0
  rw [add_zero,coverBranchPolynomial,eval_mul,eval_pow]
  exact mul_ne_zero (pow_ne_zero _ (hN Sum.inl)) (hN Sum.inr)

private theorem allChartOrders_iff (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (k : ℕ) (f : RatFunc ℂ) (hf : f ≠ 0) :
    regularCoefficientOnCover b p k f ↔
      (∀ i : IncidenceIndex, 0 ≤ finiteBranchDifferentialOrder (p i) (ramificationIndex b i) k f.num f.denom) ∧
      (∀ a : ℂ, a ∉ Set.range p → f.denom.rootMultiplicity a ≤ f.num.rootMultiplicity a) ∧
      0 ≤ infinityDifferentialOrder k f.num f.denom := by
  have hA := RatFunc.num_ne_zero hf
  have hD := RatFunc.denom_ne_zero f
  have hM (i : IncidenceIndex) : 0 < ramificationIndex b i := lt_of_lt_of_le (by decide) (ramificationIndex_ge_two b i)
  constructor
  · rintro ⟨hF,hU,hI⟩
    refine ⟨?_,?_,?_⟩
    · intro i
      obtain ⟨u,hu,hu₀,he,_⟩ := exists_finite_branch_parametrization b p hp i
      exact (finiteBranchDifferentialCoefficient_extends_iff _ _ _ (hM i) _ _ hA hD _ hu hu₀).mp
        (hF i u hu hu₀ he)
    · intro a ha
      obtain ⟨u,hu,hu₀,he⟩ := exists_finite_unramified_unit b p a ha
      exact (unramifiedDifferentialCoefficient_extends_iff _ _ _ _ hA hD _ hu hu₀).mp (hU a ha u hu hu₀ he)
    · obtain ⟨u,hu,hu₀,he,_⟩ := exists_infinity_parametrization b p
      exact (infinityDifferentialCoefficient_extends_iff _ _ _ hA hD _ hu hu₀).mp (hI u hu hu₀ he)
  · rintro ⟨hF,hU,hI⟩
    refine ⟨?_,?_,?_⟩
    · intro i u hu hu₀ _
      exact (finiteBranchDifferentialCoefficient_extends_iff _ _ _ (hM i) _ _ hA hD _ hu hu₀).mpr (hF i)
    · intro a ha u hu hu₀ _
      exact (unramifiedDifferentialCoefficient_extends_iff _ _ _ _ hA hD _ hu hu₀).mpr (hU a ha)
    · intro u hu hu₀ _
      exact (infinityDifferentialCoefficient_extends_iff _ _ _ hA hD _ hu hu₀).mpr hI

theorem regular_zeroCoefficient (b : CoverType) (p : IncidenceIndex → ℂ) (k : ℕ) :
    regularCoefficientOnCover b p k 0 := by
  refine ⟨?_,?_,?_⟩
  · intro i u _ _ _
    exact ⟨0,analyticAt_const,Filter.Eventually.of_forall (fun s => by simp [finiteBranchDifferentialCoefficient])⟩
  · intro a ha u _ _ _
    exact ⟨0,analyticAt_const,Filter.Eventually.of_forall (fun s => by simp)⟩
  · intro u _ _ _
    exact ⟨0,analyticAt_const,Filter.Eventually.of_forall (fun s => by simp [infinityDifferentialCoefficient])⟩

private theorem rootMultiplicity_one_complex (a : ℂ) : (1 : ℂ[X]).rootMultiplicity a = 0 :=
  rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot])

/-- The holomorphic condition for the form `f(t)dt/y` forces the
rational function (f) to be constant. -/
theorem constant_of_regular_firstCoefficient (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (f : RatFunc ℂ) (h : regularCoefficientOnCover b p 1 f) :
    ∃ c : ℂ, f = algebraMap ℂ[X] (RatFunc ℂ) (C c) := by
  by_cases hf : f = 0
  · exact ⟨0,by simp [hf]⟩
  obtain ⟨hB,hU,hI⟩ := (allChartOrders_iff b p hp 1 f hf).mp h
  have hDen := denom_eq_one_of_rootMultiplicities_le f hf (fun a => by
    by_cases ha : a ∈ Set.range p
    · obtain ⟨i,rfl⟩ := ha
      exact (firstCharacter_finiteBranchOrder_nonneg_iff b p i _ _).mp (hB i)
    · exact hU a ha)
  simp [infinityDifferentialOrder,hDen] at hI
  have hCast : f = algebraMap ℂ[X] (RatFunc ℂ) f.num := by
    simpa [hDen] using (RatFunc.num_div_denom f).symm
  exact ⟨f.num.coeff 0,hCast.trans (congrArg _ (eq_C_of_natDegree_eq_zero hI))⟩

/-- The holomorphic condition for `f(t)dt/y^(d−1)` gives the
branch-polynomial factor and leaves at most degree four. -/
theorem oppositeFactor_of_regular_coefficient (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (f : RatFunc ℂ)
    (h : regularCoefficientOnCover b p (b.coverDegree-1) f) :
    ∃ P : ℂ[X], P.natDegree ≤ 4 ∧
      f = algebraMap ℂ[X] (RatFunc ℂ) (P * oppositeBranchFactor b p) := by
  by_cases hf : f = 0
  · exact ⟨0,by simp,by simp [hf]⟩
  obtain ⟨hB,hU,hI⟩ := (allChartOrders_iff b p hp _ f hf).mp h
  have hExtra (i : IncidenceIndex) := (oppositeCharacter_finiteBranchOrder_nonneg_iff b p i _ _).mp (hB i)
  have hDen := denom_eq_one_of_rootMultiplicities_le f hf (fun a => by
    by_cases ha : a ∈ Set.range p
    · obtain ⟨i,rfl⟩ := ha
      have := hExtra i
      omega
    · exact hU a ha)
  obtain ⟨P,hP⟩ := oppositeBranchFactor_dvd b p hp _ (RatFunc.num_ne_zero hf)
    (fun i => by have := hExtra i; omega)
  have hCast : f = algebraMap ℂ[X] (RatFunc ℂ) f.num := by
    simpa [hDen] using (RatFunc.num_div_denom f).symm
  have hP₀ : P ≠ 0 := by intro e; rw [e,mul_zero] at hP; exact RatFunc.num_ne_zero hf hP
  simp only [infinityDifferentialOrder,hDen,natDegree_one,Nat.cast_zero,add_zero] at hI
  rw [hP,natDegree_mul (oppositeBranchFactor_ne_zero b p) hP₀,oppositeBranchFactor_degree] at hI
  refine ⟨P,?_,hCast.trans (congrArg _ (hP.trans (mul_comm _ _)))⟩
  cases b <;> norm_num [CoverType.coverDegree,CoverType.firstExponent] at hI <;> omega

/-- Every constant multiple of the first differential extends on all
charts, with the chart functions fixed by the actual Kummer equations. -/
theorem regular_firstConstantCoefficient (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (c : ℂ) :
    regularCoefficientOnCover b p 1 (algebraMap ℂ[X] (RatFunc ℂ) (C c)) := by
  by_cases hf : algebraMap ℂ[X] (RatFunc ℂ) (C c) = 0
  · rw [hf]
    exact regular_zeroCoefficient b p 1
  apply (allChartOrders_iff b p hp 1 _ hf).mpr
  simp only [RatFunc.denom_algebraMap,RatFunc.num_algebraMap,rootMultiplicity_one_complex,zero_le,implies_true,true_and]
  constructor
  · intro i
    exact (firstCharacter_finiteBranchOrder_nonneg_iff b p i _ _).mpr (by simp)
  · simp [infinityDifferentialOrder]

private theorem oppositeBranchFactor_has_branch_zero (b : CoverType) (p : IncidenceIndex → ℂ)
    (i : IncidenceIndex) : (X - C (p i)) ^ oppositeBranchExponent b i ∣ oppositeBranchFactor b p := by
  cases b <;> cases i <;> simp [oppositeBranchExponent,oppositeBranchFactor,CoverType.firstExponent]
  rename_i i
  exact Finset.dvd_prod_of_mem (fun j : Fin 4 => X - C (p (.inl j))) (Finset.mem_univ i)

/-- The degree bound and branch factor are sufficient for holomorphic
extension on all charts of the opposite character. -/
theorem regular_oppositePolynomialCoefficient (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (P : ℂ[X]) (hP : P.natDegree ≤ 4) :
    regularCoefficientOnCover b p (b.coverDegree-1)
      (algebraMap ℂ[X] (RatFunc ℂ) (P * oppositeBranchFactor b p)) := by
  let Q := P * oppositeBranchFactor b p
  by_cases hf : algebraMap ℂ[X] (RatFunc ℂ) Q = 0
  · change regularCoefficientOnCover b p _ (algebraMap ℂ[X] (RatFunc ℂ) Q)
    rw [hf]
    exact regular_zeroCoefficient b p _
  apply (allChartOrders_iff b p hp _ _ hf).mpr
  have hQ : Q ≠ 0 := by intro e; apply hf; rw [e,map_zero]
  have hP₀ : P ≠ 0 := by intro e; apply hQ; simp [Q,e]
  change (∀ i : IncidenceIndex, 0 ≤ finiteBranchDifferentialOrder (p i) (ramificationIndex b i)
    (b.coverDegree-1) (RatFunc.num (algebraMap ℂ[X] (RatFunc ℂ) Q)) (RatFunc.denom (algebraMap ℂ[X] (RatFunc ℂ) Q))) ∧
    _
  simp only [RatFunc.denom_algebraMap,RatFunc.num_algebraMap,rootMultiplicity_one_complex,zero_le,implies_true,true_and]
  constructor
  · intro i
    apply (oppositeCharacter_finiteBranchOrder_nonneg_iff b p i Q 1).mpr
    simp only [rootMultiplicity_one_complex,zero_add]
    exact (le_rootMultiplicity_iff hQ).mpr
      ((oppositeBranchFactor_has_branch_zero b p i).trans (dvd_mul_left _ _))
  · simp only [infinityDifferentialOrder,natDegree_one,Nat.cast_zero,add_zero,Q,
      natDegree_mul hP₀ (oppositeBranchFactor_ne_zero b p),oppositeBranchFactor_degree]
    cases b <;> norm_num [CoverType.coverDegree,CoverType.firstExponent] <;> omega

#print axioms constant_of_regular_firstCoefficient
#print axioms oppositeFactor_of_regular_coefficient
#print axioms regular_firstConstantCoefficient
#print axioms regular_oppositePolynomialCoefficient

end

end Mumford.CyclicPeriodField
