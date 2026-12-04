import Mumford.CubicToricWeights

/-! The affine monomial maps of the integral Newton charts and their
strict-transform equations. -/

namespace Mumford.Cubic.Toric

open MvPolynomial
open scoped Polynomial

noncomputable section
set_option maxHeartbeats 4500000

def chartPower (a : Fin 29) (d : NewtonVariable →₀ ℕ) (i : Fin 5) : ℕ :=
  Finsupp.weight (naturalWeight ((chart a).point i)) d

def minPower (a : Fin 29) : Fin 5 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (minimumExponent a)

def strictPower (a : Fin 29) (d : NewtonVariable →₀ ℕ) : Fin 5 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => chartPower a d i - minimumExponent a i)

def monomialMap (a : Fin 29) (y : Fin 5 → ℂ) (j : NewtonVariable) : ℂ :=
  ∏ i, y i ^ naturalWeight ((chart a).point i) j

def strictPolynomial (a : Fin 29) (F : MvPolynomial NewtonVariable ℂ) : MvPolynomial (Fin 5) ℂ :=
  ∑ d ∈ F.support, monomial (strictPower a d) (F.coeff d)

def extractMonomial (a : Fin 29) (y : Fin 5 → ℂ) : ℂ := ∏ i, y i ^ minimumExponent a i

theorem strictPower_apply (a : Fin 29) (d : NewtonVariable →₀ ℕ) (i : Fin 5) :
    strictPower a d i = chartPower a d i - minimumExponent a i := rfl

theorem eval_monomial_eq_finite_product {σ : Type*} [Fintype σ] (x : σ → ℂ)
    (d : σ →₀ ℕ) (r : ℂ) : eval x (monomial d r) = r * ∏ i, x i ^ d i := by
  rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

theorem monomialMap_power_product (a : Fin 29) (y : Fin 5 → ℂ) (d : NewtonVariable →₀ ℕ) :
    (∏ j, monomialMap a y j ^ d j) = ∏ i, y i ^ chartPower a d i := by
  unfold monomialMap
  simp only [← Finset.prod_pow]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  unfold chartPower
  rw [Finsupp.weight_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro j _
  change (y i ^ naturalWeight ((chart a).point i) j) ^ d j =
    y i ^ (d j * naturalWeight ((chart a).point i) j)
  rw [Nat.mul_comm (d j),pow_mul]

theorem eval_monomialMap_term (a : Fin 29) (y : Fin 5 → ℂ) (d : NewtonVariable →₀ ℕ)
    (r : ℂ) (h : ∀ i, minimumExponent a i ≤ chartPower a d i) :
    eval (monomialMap a y) (monomial d r) =
      extractMonomial a y * eval y (monomial (strictPower a d) r) := by
  simp only [eval_monomial_eq_finite_product,monomialMap_power_product,extractMonomial,mul_left_comm _ r]
  apply congrArg (fun z : ℂ => r * z)
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_add,strictPower_apply,Nat.add_sub_of_le (h i)]

/-- Exact pullback and factorization of the corrected affine witness
equation on every displayed unimodular Newton chart. -/
theorem eval_normalized_eq_extracted_strict (κ δ : ℂ) (f : NewtonAxis → ℂ[X])
    (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f) (G : MvPolynomial NewtonVariable ℂ)
    (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i)
    (a : Fin 29) (y : Fin 5 → ℂ) :
    let F := normalizedLocalPolynomial κ δ f + G
    eval (monomialMap a y) F = extractMonomial a y * eval y (strictPolynomial a F) := by
  dsimp only
  conv_lhs => rw [(normalizedLocalPolynomial κ δ f + G).as_sum]
  simp only [map_sum,strictPolynomial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  exact eval_monomialMap_term a y d _ (fun i => normalized_chart_exponent_le κ δ f hκ ht G hG a i d hd)

private theorem chart_missing_coordinate (a : Fin 29) :
    ∃ k : Fin 5, ∀ i, ((chart a).point i).val ≠ k.val := by
  revert a
  decide

/-- Each point of the actual chart over the origin lies on at least one
coordinate hyperplane whose ray is strictly positive. -/
theorem exists_positive_ray_vanishing_at_origin (a : Fin 29) (y : Fin 5 → ℂ)
    (hy : monomialMap a y = 0) : ∃ i : Fin 5, y i = 0 ∧ 5 ≤ ((chart a).point i).val := by
  classical
  by_contra! h
  obtain ⟨k,hk⟩ := chart_missing_coordinate a
  have hZero : monomialMap a y (variableIndex.symm k) = 0 := congrFun hy _
  apply (Finset.prod_ne_zero_iff.mpr fun i _ => ?_) hZero
  by_cases hz : y i = 0
  · rw [naturalWeight,variableIndex.apply_symm_apply,coordinate_ray _ (h i hz),if_neg (hk i),pow_zero]
    exact one_ne_zero
  · exact pow_ne_zero _ hz

#print axioms eval_normalized_eq_extracted_strict
#print axioms exists_positive_ray_vanishing_at_origin

end
end Mumford.Cubic.Toric
