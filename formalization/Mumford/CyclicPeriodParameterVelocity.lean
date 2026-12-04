import Mumford.CyclicPeriodLogarithmicEquation

/-! Differentiation along a moving branch configuration gives the
native partial-fraction coefficient of the varying eigendifferential. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem periodVelocityPolynomial_eval_divisor (b : CoverType) (p v : IncidenceIndex → ℂ)
    (t : ℂ) (ht : t ∉ Set.range p) :
    (periodVelocityPolynomial b p v).eval t / (markedDivisorPolynomial p).eval t =
      ∑ i : IncidenceIndex, periodWeight b i * v i / (t-p i) := by
  change (evalRingHom t) (periodVelocityPolynomial b p v) / (markedDivisorPolynomial p).eval t = _
  rw [periodVelocityPolynomial,map_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have hT : t-p i ≠ 0 := sub_ne_zero.mpr (fun e => ht ⟨i,e.symm⟩)
  have hD : (markedDivisorComplement p i).eval t ≠ 0 := by
    change (evalRingHom t) _ ≠ 0
    rw [markedDivisorComplement,map_prod]
    refine Finset.prod_ne_zero_iff.mpr (fun j _ => ?_)
    simp only [map_sub,coe_evalRingHom,eval_X,eval_C,sub_ne_zero]
    exact fun e => ht ⟨j,e.symm⟩
  rw [coe_evalRingHom,eval_mul,eval_C,markedDivisorPolynomial_factor p i,eval_mul,eval_sub,eval_X,eval_C]
  field_simp

private theorem coverPolynomial_eval_product (b : CoverType) (p : IncidenceIndex → ℂ) (t : ℂ) :
    (coverBranchPolynomial b p).eval t = ∏ i : IncidenceIndex, (t-p i)^branchExponent b i := by
  rw [Fintype.prod_sum_type]
  change (evalRingHom t) _ = _
  rw [coverBranchPolynomial,map_mul,map_pow,firstBranchPolynomial,lastBranchPolynomial,map_prod,map_prod,
    ← Finset.prod_pow]
  simp [coe_evalRingHom,branchExponent]

theorem hasDerivAt_movingCoverPolynomial (b : CoverType) (p v : IncidenceIndex → ℂ)
    (t : ℂ) (ht : t ∉ Set.range p) :
    HasDerivAt (fun ε : ℂ => (coverBranchPolynomial b (fun i => p i+ε*v i)).eval t)
      (- (b.coverDegree : ℂ) * ((periodVelocityPolynomial b p v).eval t /
        (markedDivisorPolynomial p).eval t) * (coverBranchPolynomial b p).eval t) 0 := by
  classical
  let w (i : IncidenceIndex) (ε : ℂ) := (t-(p i+ε*v i))^branchExponent b i
  let wp (i : IncidenceIndex) := (branchExponent b i : ℂ)*(t-p i)^(branchExponent b i-1)*(-v i)
  have hW (i : IncidenceIndex) : HasDerivAt (w i) (wp i) 0 := by
    have hu : HasDerivAt (fun ε : ℂ => t-(p i+ε*v i)) (-v i) 0 := by
      simpa only [one_mul,id_eq] using (((hasDerivAt_id (0:ℂ)).mul_const (v i)).const_add (p i)).const_sub t
    simpa [w,wp,Pi.pow_def] using hu.pow (branchExponent b i)
  have hP := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => hW i)
  have hQ (ε : ℂ) : (∏ i : IncidenceIndex, w i ε) =
      (coverBranchPolynomial b (fun i => p i+ε*v i)).eval t :=
    (coverPolynomial_eval_product b _ t).symm
  have hZ : (∏ i : IncidenceIndex, w i 0) = (coverBranchPolynomial b p).eval t := by
    simpa using hQ 0
  have hCoeff (i : IncidenceIndex) : (∏ j ∈ Finset.univ.erase i, w j 0) * wp i =
      -(branchExponent b i : ℂ) * (v i / (t-p i)) * (coverBranchPolynomial b p).eval t := by
    have hT : t-p i ≠ 0 := sub_ne_zero.mpr (fun e => ht ⟨i,e.symm⟩)
    have hExp : 1 ≤ branchExponent b i := by
      cases b <;> cases i <;> simp [branchExponent,CoverType.firstExponent]
    have h := Finset.mul_prod_erase Finset.univ (fun j => w j 0) (Finset.mem_univ i)
    rw [hZ] at h
    rw [← h]
    have hPow : (t-p i)^(branchExponent b i-1)*(t-p i) = (t-p i)^branchExponent b i := by
      rw [←pow_succ,Nat.sub_add_cancel hExp]
    have hw₀ : w i 0 = (t-p i)^branchExponent b i := by simp [w]
    rw [hw₀,←hPow]
    dsimp only [wp]
    field_simp
  convert hP using 1
  · funext ε
    exact (hQ ε).symm
  · rw [periodVelocityPolynomial_eval_divisor b p v t ht,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_eq_mul,hCoeff]
    have hd : (b.coverDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr b.coverDegree_ne_zero
    have hT : t-p i ≠ 0 := sub_ne_zero.mpr (fun e => ht ⟨i,e.symm⟩)
    unfold periodWeight
    field_simp

/-- Differentiating `1/y` at a fixed unbranched base point gives the
coefficient of the moving regular eigendifferential. -/
theorem hasDerivAt_reciprocal_of_varying_cover (b : CoverType) (p v : IncidenceIndex → ℂ)
    (t : ℂ) (ht : t ∉ Set.range p) (u : ℂ → ℂ) (hu : AnalyticAt ℂ u 0) (hu₀ : u 0 ≠ 0)
    (hEq : (fun ε => (u ε)^b.coverDegree) =ᶠ[𝓝 (0:ℂ)]
      (fun ε => (coverBranchPolynomial b (fun i => p i+ε*v i)).eval t)) :
    HasDerivAt (fun ε => (u ε)⁻¹)
      (((periodVelocityPolynomial b p v).eval t / (markedDivisorPolynomial p).eval t) / u 0) 0 := by
  let n := b.coverDegree
  let q := (periodVelocityPolynomial b p v).eval t / (markedDivisorPolynomial p).eval t
  have hN : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr b.coverDegree_ne_zero
  have hZero : (u 0)^n = (coverBranchPolynomial b p).eval t := by simpa [n] using hEq.self_of_nhds
  have hd := (hu.differentiableAt.hasDerivAt.pow n).congr_of_eventuallyEq hEq.symm
  have h := hd.unique (hasDerivAt_movingCoverPolynomial b p v t ht)
  change (n : ℂ) * (u 0)^(n-1) * deriv u 0 = -(n:ℂ)*q*(coverBranchPolynomial b p).eval t at h
  rw [← hZero] at h
  have hMul : (n:ℂ)*(u 0)^(n-1) ≠ 0 := mul_ne_zero hN (pow_ne_zero _ hu₀)
  have hVel : deriv u 0 = -(q*u 0) := by
    apply mul_left_cancel₀ hMul
    have hPower : (u 0)^n = (u 0)^(n-1)*u 0 := by rw [←pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr b.coverDegree_ne_zero)]
    rw [hPower] at h
    linear_combination h
  have hi := hu.differentiableAt.hasDerivAt.inv hu₀
  rw [hVel] at hi
  change HasDerivAt u⁻¹ (q / u 0) 0
  convert hi using 1
  field_simp [hu₀]

#print axioms periodVelocityPolynomial_eval_divisor
#print axioms hasDerivAt_movingCoverPolynomial
#print axioms hasDerivAt_reciprocal_of_varying_cover

end

end Mumford.CyclicPeriodField
