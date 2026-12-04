import Mumford.CyclicLocalAnalyticRoots
import Mumford.CyclicPeriodKaehler

/-! Local analytic parametrizations at every finite branch point, and
regularity of the displayed eigendifferential pullbacks there. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

def branchExponent (b : CoverType) : IncidenceIndex → ℕ
  | .inl _ => b.firstExponent
  | .inr _ => 1

def ramificationIndex (b : CoverType) (i : IncidenceIndex) : ℕ :=
  b.coverDegree / branchExponent b i

def oppositeBranchExponent (b : CoverType) : IncidenceIndex → ℕ
  | .inl _ => b.firstExponent - 1
  | .inr _ => 0

theorem index_mul_branchExponent (b : CoverType) (i : IncidenceIndex) :
    ramificationIndex b i * branchExponent b i = b.coverDegree := by
  cases b <;> cases i <;> norm_num [ramificationIndex,branchExponent,CoverType.coverDegree,CoverType.firstExponent]

theorem ramificationIndex_ge_two (b : CoverType) (i : IncidenceIndex) :
    2 ≤ ramificationIndex b i := by
  cases b <;> cases i <;> norm_num [ramificationIndex,branchExponent,CoverType.coverDegree,CoverType.firstExponent]

theorem oppositeBranchPower_eq (b : CoverType) (i : IncidenceIndex) :
    ramificationIndex b i * oppositeBranchExponent b i + (ramificationIndex b i - 1) =
      b.coverDegree - 1 := by
  cases b <;> cases i <;> norm_num [ramificationIndex,branchExponent,oppositeBranchExponent,
    CoverType.coverDegree,CoverType.firstExponent]

private def productExcept (q : Fin 4 → ℂ) (j : Fin 4) : ℂ[X] :=
  ∏ i ∈ Finset.univ.erase j, (X - C (q i))

private theorem productExcept_eval_ne_zero (q : Fin 4 → ℂ) (j : Fin 4) (hq : Function.Injective q) :
    (productExcept q j).eval (q j) ≠ 0 := by
  change evalRingHom (q j) (productExcept q j) ≠ 0
  rw [productExcept,map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  simp only [map_sub,coe_evalRingHom,eval_X,eval_C]
  exact sub_ne_zero.mpr (fun he => (Finset.ne_of_mem_erase hi) (hq he).symm)

private theorem product_eval_ne_zero (q : Fin 4 → ℂ) (z : ℂ) (hq : ∀ i, z ≠ q i) :
    (evalRingHom z) (∏ i : Fin 4, (X - C (q i))) ≠ 0 := by
  rw [map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  simpa only [map_sub,coe_evalRingHom,eval_X,eval_C,sub_ne_zero] using hq i

private theorem branchProduct_split (q : Fin 4 → ℂ) (j : Fin 4) :
    (∏ i : Fin 4, (X - C (q i))) = (X - C (q j)) * productExcept q j :=
  (Finset.mul_prod_erase Finset.univ (fun i : Fin 4 => X - C (q i)) (Finset.mem_univ j)).symm

def localCoverFactor (b : CoverType) (p : IncidenceIndex → ℂ) : IncidenceIndex → ℂ[X]
  | .inl j => (productExcept (p ∘ Sum.inl) j) ^ b.firstExponent * lastBranchPolynomial p
  | .inr j => (firstBranchPolynomial p) ^ b.firstExponent * productExcept (p ∘ Sum.inr) j

theorem coverBranchPolynomial_at_branch (b : CoverType) (p : IncidenceIndex → ℂ)
    (i : IncidenceIndex) :
    coverBranchPolynomial b p = (X - C (p i)) ^ branchExponent b i * localCoverFactor b p i := by
  rcases i with i | i
  · rw [coverBranchPolynomial,firstBranchPolynomial,branchProduct_split _ i,mul_pow]
    simp only [branchExponent,localCoverFactor, Function.comp_def,mul_assoc]
  · rw [coverBranchPolynomial,lastBranchPolynomial, branchProduct_split _ i]
    simp only [branchExponent,localCoverFactor,Function.comp_def,pow_one]
    ac_rfl

theorem localCoverFactor_eval_ne_zero (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (i : IncidenceIndex) :
    (localCoverFactor b p i).eval (p i) ≠ 0 := by
  rcases i with i | i
  · change evalRingHom (p (.inl i)) (productExcept (p ∘ Sum.inl) i ^ b.firstExponent * lastBranchPolynomial p) ≠ 0
    rw [map_mul,map_pow]
    refine mul_ne_zero (pow_ne_zero _ (productExcept_eval_ne_zero _ _ (hp.comp Sum.inl_injective))) ?_
    exact product_eval_ne_zero (p ∘ Sum.inr) _ (fun j h => nomatch hp h)
  · change evalRingHom (p (.inr i)) (firstBranchPolynomial p ^ b.firstExponent * productExcept (p ∘ Sum.inr) i) ≠ 0
    rw [map_mul,map_pow]
    refine mul_ne_zero (pow_ne_zero _ ?_) (productExcept_eval_ne_zero _ _ (hp.comp Sum.inr_injective))
    exact product_eval_ne_zero (p ∘ Sum.inl) _ (fun j h => nomatch hp h)

def localOppositeNumerator (b : CoverType) (p : IncidenceIndex → ℂ) (j : Fin 5) : IncidenceIndex → ℂ[X]
  | .inl i => X ^ (j : ℕ) * (productExcept (p ∘ Sum.inl) i) ^ (b.firstExponent - 1)
  | .inr _ => oppositeNumerator b p j

theorem oppositeNumerator_at_branch (b : CoverType) (p : IncidenceIndex → ℂ) (j : Fin 5)
    (i : IncidenceIndex) :
    oppositeNumerator b p j = (X - C (p i)) ^ oppositeBranchExponent b i *
      localOppositeNumerator b p j i := by
  rcases i with i | i
  · rw [oppositeNumerator,firstBranchPolynomial,branchProduct_split _ i,mul_pow]
    simp only [oppositeBranchExponent,localOppositeNumerator,Function.comp_def]
    ring
  · simp only [oppositeBranchExponent,localOppositeNumerator,pow_zero,one_mul]

theorem polynomial_eval_analyticAt (p : ℂ[X]) (x : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => p.eval z) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add,Pi.add_def] using hp.add hq
  | monomial n c =>
    have h : AnalyticAt ℂ (fun z : ℂ => c * z ^ n) x := analyticAt_const.mul (analyticAt_id.pow n)
    simpa only [eval_monomial] using h

def branchParameter (b : CoverType) (p : IncidenceIndex → ℂ) (i : IncidenceIndex) (s : ℂ) : ℂ :=
  p i + s ^ ramificationIndex b i

theorem branchParameter_hasDerivAt (b : CoverType) (p : IncidenceIndex → ℂ) (i : IncidenceIndex) (s : ℂ) :
    HasDerivAt (branchParameter b p i) ((ramificationIndex b i : ℂ) * s ^ (ramificationIndex b i - 1)) s :=
  (hasDerivAt_pow (ramificationIndex b i) s).const_add (p i)

private theorem branchParameter_analytic (b : CoverType) (p : IncidenceIndex → ℂ) (i : IncidenceIndex) :
    AnalyticAt ℂ (branchParameter b p i) 0 :=
  analyticAt_const.add (analyticAt_id.pow _)

/-- On the explicit finite ramification charts the displayed linear and
opposite eigendifferentials pull back to holomorphic forms at the origin. -/
theorem exists_finite_branch_parametrization (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (i : IncidenceIndex) :
    let T := branchParameter b p i
    let m := ramificationIndex b i
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℂ), (s * u s) ^ b.coverDegree = (coverBranchPolynomial b p).eval (T s)) ∧
      (∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧
        f =ᶠ[𝓝[≠] (0 : ℂ)] fun s => (m : ℂ) * s ^ (m - 1) / (s * u s)) ∧
      ∀ j : Fin 5, ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧
        f =ᶠ[𝓝[≠] (0 : ℂ)] fun s =>
          (oppositeNumerator b p j).eval (T s) * ((m : ℂ) * s ^ (m - 1)) /
            (s * u s) ^ (b.coverDegree - 1) := by
  let T := branchParameter b p i
  let m := ramificationIndex b i
  have hm : 2 ≤ m := ramificationIndex_ge_two b i
  have hT : AnalyticAt ℂ T 0 := branchParameter_analytic b p i
  have hT0 : T 0 = p i := by
    change p i + (0 : ℂ) ^ m = p i
    rw [zero_pow (by omega : m ≠ 0),add_zero]
  have hTa (s : ℂ) : T s - p i = s ^ m := by
    dsimp [T, branchParameter, m]
    ring
  obtain ⟨v,hv,hv₀,hR⟩ := exists_analytic_nth_root_at (fun z => (localCoverFactor b p i).eval z) (p i)
    b.coverDegree (polynomial_eval_analyticAt _ _) (localCoverFactor_eval_ne_zero b p hp i)
    (Nat.pos_of_ne_zero b.coverDegree_ne_zero)
  let u := v ∘ T
  have hu : AnalyticAt ℂ u 0 := (show AnalyticAt ℂ v (T 0) by rwa [hT0]).comp hT
  have hu₀ : u 0 ≠ 0 := by change v (T 0) ≠ 0; rw [hT0]; exact hv₀
  refine ⟨u,hu,hu₀,?_,?_,?_⟩
  · have hR' : ∀ᶠ s in 𝓝 (0 : ℂ), u s ^ b.coverDegree = (localCoverFactor b p i).eval (T s) := by
      have h := hT.continuousAt.tendsto
      rw [hT0] at h
      exact h.eventually hR
    filter_upwards [hR'] with s hs
    rw [mul_pow,hs,coverBranchPolynomial_at_branch b p i,eval_mul,eval_pow,eval_sub,eval_X,eval_C,
      hTa s,← pow_mul,index_mul_branchExponent]
  · obtain ⟨f,hf,hEq⟩ := analytic_extension_of_canceled_uniformizer (fun _ => (m : ℂ)) u (m - 1) 1
      analyticAt_const hu hu₀ (by omega)
    refine ⟨f,hf,hEq.mono fun s hs => ?_⟩
    change f s = (m : ℂ) * s ^ (m-1) / (s * u s)
    simpa only [pow_one, mul_comm (s ^ (m-1)) (m : ℂ)] using hs
  · intro j
    let w (s : ℂ) := (m : ℂ) * (localOppositeNumerator b p j i).eval (T s)
    have hw : AnalyticAt ℂ w 0 := analyticAt_const.mul ((polynomial_eval_analyticAt _ _).comp hT)
    obtain ⟨f,hf,hEq⟩ := analytic_extension_of_canceled_uniformizer w
      (fun s => u s ^ (b.coverDegree - 1)) (b.coverDegree - 1) (b.coverDegree - 1)
      hw (hu.pow _) (pow_ne_zero _ hu₀) le_rfl
    refine ⟨f,hf,hEq.mono fun s hs => ?_⟩
    change f s = (oppositeNumerator b p j).eval (T s) * ((m : ℂ) * s ^ (m - 1)) /
      (s * u s) ^ (b.coverDegree - 1)
    change f s = s ^ (b.coverDegree - 1) * w s / (s ^ (b.coverDegree - 1) * u s ^ (b.coverDegree - 1)) at hs
    rw [hs,oppositeNumerator_at_branch b p j i,eval_mul,eval_pow,eval_sub,eval_X,eval_C,hTa s,mul_pow]
    have h := oppositeBranchPower_eq b i
    change m * oppositeBranchExponent b i + (m - 1) = b.coverDegree - 1 at h
    have hn : s ^ (b.coverDegree - 1) * w s =
        (s^m) ^ oppositeBranchExponent b i * (localOppositeNumerator b p j i).eval (T s) *
          ((m : ℂ) * s ^ (m - 1)) := by
      rw [← h,pow_add,pow_mul]
      dsimp only [w]
      ring
    rw [hn]

#print axioms exists_finite_branch_parametrization

end

end Mumford.CyclicPeriodField
