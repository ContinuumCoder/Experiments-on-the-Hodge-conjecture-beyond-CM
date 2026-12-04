import Mumford.CubicToricStratum

/-! Transversality of the actual strict transform along the Newton
modification above either witness singularity. -/

namespace Mumford.Cubic.Toric

open MvPolynomial
open scoped Matrix Polynomial

noncomputable section
set_option maxHeartbeats 5500000

private theorem logWeight_injective (a : Fin 29) (v : NewtonVariable → ℂ)
    (h : ∀ i, (∑ j, (naturalWeight ((chart a).point i) j : ℂ) * v j) = 0) :
    ∀ j, v j = 0 := by
  let R : Matrix (Fin 5) (Fin 5) ℂ := (chartMatrix a).map (Int.castRingHom ℂ)
  let I : Matrix (Fin 5) (Fin 5) ℂ := (chartInverse a).map (Int.castRingHom ℂ)
  let v' : Fin 5 → ℂ := v ∘ variableIndex.symm
  have hInt : chartInverse a * chartMatrix a = 1 :=
    mul_eq_one_comm.mp (chartMatrix_mul_inverse a)
  have hInv : I * R = 1 := by
    have h' := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℤ => M.map (Int.castRingHom ℂ)) hInt
    simpa only [Matrix.map_mul,Matrix.map_one, map_zero, map_one,I,R] using h'
  have hZero : R *ᵥ v' = 0 := by
    funext i
    change (∑ j : Fin 5, ((ray ((chart a).point i) j : ℤ) : ℂ) * v' j) = 0
    rw [← variableIndex.sum_comp (fun j => ((ray ((chart a).point i) j : ℤ) : ℂ) * v' j)]
    simpa [v',naturalWeight] using h i
  have hv : v' = 0 := calc
    v' = (1 : Matrix (Fin 5) (Fin 5) ℂ) *ᵥ v' := (Matrix.one_mulVec _).symm
    _ = (I*R) *ᵥ v' := by rw [hInv]
    _ = 0 := by rw [← Matrix.mulVec_mulVec,hZero, Matrix.mulVec_zero]
  intro j
  simpa [v'] using congrFun hv (variableIndex j)

private theorem chartPower_as_weighted_sum (a : Fin 29) (d : NewtonVariable →₀ ℕ) (i : Fin 5) :
    (∑ j, (naturalWeight ((chart a).point i) j : ℂ) * (d j : ℂ)) = (chartPower a d i : ℂ) := by
  simp [chartPower,Finsupp.weight_eq_sum,nsmul_eq_mul,Nat.cast_sum,mul_comm]

/-- At every zero of the strict-transform equation above the witness
singularity, a partial derivative along its coordinate stratum is nonzero. -/
theorem strictPolynomial_transverse_over_origin
    (κ δ : ℂ) (f : NewtonAxis → ℂ[X])
    (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f) (G : MvPolynomial NewtonVariable ℂ)
    (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i) (a : Fin 29) (y : Fin 5 → ℂ)
    (hOrigin : monomialMap a y = 0)
    (hStrict : eval y (strictPolynomial a (normalizedLocalPolynomial κ δ f + G)) = 0) :
    ∃ i : Fin 5, y i ≠ 0 ∧
      eval y (pderiv i (strictPolynomial a (normalizedLocalPolynomial κ δ f + G))) ≠ 0 := by
  classical
  by_contra! h
  let F := normalizedLocalPolynomial κ δ f + G
  let S := vanishingCoordinates y
  let D := stratumSupport a S F
  let y' := fillZeros y
  let x := monomialMap a y'
  let c (d : NewtonVariable →₀ ℕ) := eval y' (monomial (strictPower a d) (F.coeff d))
  let m := extractMonomial a y'
  let w := stratumWeight a S
  let P := weightedHomogeneousComponent w (newtonMinimum w) F
  have hF (d) (hd : d ∈ F.support) (i) : minimumExponent a i ≤ chartPower a d i :=
    normalized_chart_exponent_le κ δ f hκ ht G hG a i d hd
  have hP : P = ∑ d ∈ D, monomial d (F.coeff d) := stratum_initial_eq_sum a S F hF
  have hx (j) : x j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (fillZeros_ne_zero y i)
  have hm (d) (hd : d ∈ D) : eval x (monomial d (F.coeff d)) = m * c d :=
    eval_monomialMap_term a y' d _ (hF d (Finset.mem_filter.mp hd).1)
  have hConst : (∑ d ∈ D, c d) = 0 := by
    calc
      _ = ∑ d ∈ F.support, eval y (monomial (strictPower a d) (F.coeff d)) := by
        simpa [D,S,F,c,y'] using (eval_strictStratum_filter a F y (fun _ => 1)).symm
      _ = eval y (strictPolynomial a F) := by rw [strictPolynomial,map_sum]
      _ = 0 := hStrict
  have hLogStrict (i) : (∑ d ∈ D, (strictPower a d i : ℂ) * c d) = 0 := by
    by_cases hY : y i = 0
    · apply Finset.sum_eq_zero
      intro d hd
      have hPow := (Finset.mem_filter.mp hd).2 i ((mem_vanishingCoordinates y i).mpr hY)
      simp [hPow]
    · calc
        _ = ∑ d ∈ F.support, (strictPower a d i : ℂ) * eval y (monomial (strictPower a d) (F.coeff d)) :=
          (eval_strictStratum_filter a F y (fun d => (strictPower a d i : ℂ))).symm
        _ = y i * eval y (pderiv i (strictPolynomial a F)) := (eval_log_derivative_sum y i F.support
          (strictPower a) F.coeff).symm
        _ = 0 := by rw [h i hY,mul_zero]
  have hLog (i) : (∑ d ∈ D, (chartPower a d i : ℂ) * c d) = 0 := by
    calc
      _ = (∑ d ∈ D, (strictPower a d i : ℂ) * c d) + (minimumExponent a i : ℂ) * ∑ d ∈ D, c d := by
        rw [Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro d hd
        have hAdd : strictPower a d i + minimumExponent a i = chartPower a d i :=
          Nat.sub_add_cancel (hF d (Finset.mem_filter.mp hd).1 i)
        rw [← hAdd,Nat.cast_add,add_mul]
      _ = 0 := by rw [hLogStrict,hConst,mul_zero,add_zero]
  let v (j : NewtonVariable) := x j * eval x (pderiv j P)
  have hRow (i : Fin 5) : (∑ j, (naturalWeight ((chart a).point i) j : ℂ) * v j) = 0 := by
    simp only [v,hP,eval_log_derivative_sum,Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ d ∈ D, (chartPower a d i : ℂ) * (m * c d) := by
        apply Finset.sum_congr rfl
        intro d hd
        simp only [← mul_assoc, ← Finset.sum_mul,chartPower_as_weighted_sum,hm d hd]
      _ = m * ∑ d ∈ D, (chartPower a d i : ℂ) * c d := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => by ring
      _ = 0 := by rw [hLog,mul_zero]
  obtain ⟨j,hj⟩ := normalized_positive_face_nondegenerate κ δ f hκ ht G hG w
    (stratumWeight_positive_over_origin a y hOrigin) x hx
  exact (mul_ne_zero (hx j) hj) (logWeight_injective a v hRow j)

#print axioms strictPolynomial_transverse_over_origin

end
end Mumford.Cubic.Toric
