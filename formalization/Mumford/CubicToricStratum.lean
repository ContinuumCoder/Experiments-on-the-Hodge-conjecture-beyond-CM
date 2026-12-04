import Mumford.CubicToricStrictTransform

/-! The restriction to a coordinate stratum of a strict-transform
equation is the corresponding compact initial form on the torus. -/

namespace Mumford.Cubic.Toric

open MvPolynomial
open scoped Polynomial

noncomputable section
set_option maxHeartbeats 4500000

def stratumWeight (a : Fin 29) (S : Finset (Fin 5)) (j : NewtonVariable) : ℝ :=
  ∑ i ∈ S, realWeight ((chart a).point i) j

def stratumMinimum (a : Fin 29) (S : Finset (Fin 5)) : ℕ :=
  ∑ i ∈ S, minimumExponent a i

def vanishingCoordinates (y : Fin 5 → ℂ) : Finset (Fin 5) :=
  Finset.univ.filter (fun i => y i = 0)

def fillZeros (y : Fin 5 → ℂ) (i : Fin 5) : ℂ := if y i = 0 then 1 else y i

theorem fillZeros_ne_zero (y : Fin 5 → ℂ) (i : Fin 5) : fillZeros y i ≠ 0 := by
  by_cases hy : y i = 0 <;> simp [fillZeros,hy]

theorem mem_vanishingCoordinates (y : Fin 5 → ℂ) (i : Fin 5) :
    i ∈ vanishingCoordinates y ↔ y i = 0 := by
  simp [vanishingCoordinates]

theorem stratumWeight_positive_over_origin (a : Fin 29) (y : Fin 5 → ℂ)
    (hy : monomialMap a y = 0) (j : NewtonVariable) :
    0 < stratumWeight a (vanishingCoordinates y) j := by
  obtain ⟨i,hi,hRay⟩ := exists_positive_ray_vanishing_at_origin a y hy
  have hPos : 0 < realWeight ((chart a).point i) j := by
    change (0 : ℝ) < (ray ((chart a).point i) (variableIndex j) : ℝ)
    exact_mod_cast noncoordinate_ray_positive ((chart a).point i) hRay (variableIndex j)
  exact hPos.trans_le (Finset.single_le_sum (f := fun i => realWeight ((chart a).point i) j)
    (fun k _ => Nat.cast_nonneg _) ((mem_vanishingCoordinates y i).mpr hi))

theorem stratumMinimum_eq (a : Fin 29) (S : Finset (Fin 5)) :
    newtonMinimum (stratumWeight a S) = (stratumMinimum a S : ℝ) := by
  let w := stratumWeight a S
  let v := (chart a).vertex
  let W (w : NewtonVariable → ℝ) : Fin 6 → ℝ :=
    ![2 * w .z,cubicWeight w,4 * w .t,4 * w .p,4 * w .q,4 * w .r]
  have hW (b : Fin 6) : W w b = ∑ i ∈ S, (exponentWeight ((chart a).point i) b : ℝ) := by
    have he (i : Fin 5) : (exponentWeight ((chart a).point i) b : ℝ) = W (realWeight ((chart a).point i)) b :=
      (congrFun (vertexWeight_eq ((chart a).point i)) b).symm
    simp_rw [he]
    fin_cases b <;> simp [W,w,stratumWeight,cubicWeight,Finset.mul_sum,Finset.sum_add_distrib]
  have hm : (stratumMinimum a S : ℝ) = W w v := by
    rw [hW]
    simp [stratumMinimum,v,minimumExponent,Nat.cast_sum]
  change Finset.univ.inf' Finset.univ_nonempty (W w) = _
  rw [hm]
  apply le_antisymm (Finset.inf'_le _ (Finset.mem_univ _))
  apply Finset.le_inf'
  intro b _
  rw [hW,hW]
  exact Finset.sum_le_sum fun i _ => by exact_mod_cast chart_has_common_minimum a i b

theorem stratumWeight_on_exponent (a : Fin 29) (S : Finset (Fin 5)) (d : NewtonVariable →₀ ℕ) :
    Finsupp.weight (stratumWeight a S) d = (∑ i ∈ S, chartPower a d i : ℕ) := by
  simp only [Nat.cast_sum,chartPower,Finsupp.weight_eq_sum,stratumWeight]
  simp only [nsmul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [realWeight,Nat.cast_mul]

theorem on_stratum_face_iff (a : Fin 29) (S : Finset (Fin 5)) (d : NewtonVariable →₀ ℕ)
    (hd : ∀ i, minimumExponent a i ≤ chartPower a d i) :
    Finsupp.weight (stratumWeight a S) d = newtonMinimum (stratumWeight a S) ↔
      ∀ i ∈ S, strictPower a d i = 0 := by
  rw [stratumMinimum_eq,stratumWeight_on_exponent,Nat.cast_inj]
  have hAdd : (∑ i ∈ S, strictPower a d i) + stratumMinimum a S = ∑ i ∈ S, chartPower a d i := by
    simp only [stratumMinimum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hd i)
  rw [← hAdd]
  calc
    _ ↔ (∑ i ∈ S, strictPower a d i) = 0 := by omega
    _ ↔ _ := Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le _)

def stratumSupport (a : Fin 29) (S : Finset (Fin 5)) (F : MvPolynomial NewtonVariable ℂ) :
    Finset (NewtonVariable →₀ ℕ) :=
  F.support.filter (fun d => ∀ i ∈ S, strictPower a d i = 0)

theorem stratum_initial_eq_sum (a : Fin 29) (S : Finset (Fin 5)) (F : MvPolynomial NewtonVariable ℂ)
    (hF : ∀ d ∈ F.support, ∀ i, minimumExponent a i ≤ chartPower a d i) :
    weightedHomogeneousComponent (stratumWeight a S) (newtonMinimum (stratumWeight a S)) F =
      ∑ d ∈ stratumSupport a S F, monomial d (F.coeff d) := by
  rw [weightedHomogeneousComponent_apply]
  apply Finset.sum_congr
  · ext d
    simp only [stratumSupport,Finset.mem_filter]
    exact and_congr_right fun hd => on_stratum_face_iff a S d (hF d hd)
  · intro d _
    rfl

theorem eval_strictStratum_filter (a : Fin 29) (F : MvPolynomial NewtonVariable ℂ)
    (y : Fin 5 → ℂ) (g : (NewtonVariable →₀ ℕ) → ℂ) :
    (∑ d ∈ F.support, g d * eval y (monomial (strictPower a d) (F.coeff d))) =
      ∑ d ∈ stratumSupport a (vanishingCoordinates y) F,
        g d * eval (fillZeros y) (monomial (strictPower a d) (F.coeff d)) := by
  classical
  rw [stratumSupport,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : ∀ i ∈ vanishingCoordinates y, strictPower a d i = 0
  · rw [if_pos hd]
    simp only [eval_monomial_eq_finite_product]
    apply congrArg (fun w : ℂ => g d * (F.coeff d * w))
    apply Finset.prod_congr rfl
    intro i _
    by_cases hy : y i = 0
    · simp [fillZeros,hy,hd i ((mem_vanishingCoordinates y i).mpr hy)]
    · simp [fillZeros,hy]
  · rw [if_neg hd,eval_monomial_eq_finite_product]
    push_neg at hd
    obtain ⟨i,hi,hExp⟩ := hd
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [(mem_vanishingCoordinates y i).mp hi,zero_pow hExp]),mul_zero,mul_zero]

theorem eval_log_derivative_sum {σ ι : Type*} (x : σ → ℂ) (i : σ)
    (D : Finset ι) (e : ι → σ →₀ ℕ) (c : ι → ℂ) :
    x i * eval x (pderiv i (∑ d ∈ D, monomial (e d) (c d))) =
      ∑ d ∈ D, (e d i : ℂ) * eval x (monomial (e d) (c d)) := by
  rw [← eval_X (f := x), ← map_mul]
  simp only [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [X_mul_pderiv_monomial, map_nsmul, nsmul_eq_mul]

#print axioms stratum_initial_eq_sum
#print axioms eval_strictStratum_filter

end
end Mumford.Cubic.Toric
