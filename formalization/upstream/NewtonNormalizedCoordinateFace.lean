import Mumford.NewtonAnalyticIsolation

/-! A common Newton weight for the leading monomials and the
coordinates that survive normalization of the secant direction. -/

namespace Mumford.Cubic

open Filter Set MvPolynomial
open scoped Topology

noncomputable section
set_option maxHeartbeats 2500000

variable {ι : Type*} [Fintype ι]

private theorem monomialValue_add (x : ι → ℂ) (a b : ι →₀ ℕ) :
    monomialValue x (a + b) = monomialValue x a * monomialValue x b := by
  simp only [monomialValue,Finsupp.add_apply,pow_add,Finset.prod_mul_distrib]

private theorem monomialValue_coordinate (x : ι → ℂ) (i : ι) :
    monomialValue x (Finsupp.single i 1) = x i := by
  classical
  rw [monomialValue,Finset.prod_eq_single i]
  · simp
  · intro j _ h
    simp [Finsupp.single_eq_of_ne h]
  · simp

private theorem normalizedCoordinates_norm {x : ι → ℂ} (hx : x ≠ 0) :
    ‖fun i => x i / (‖x‖ : ℂ)‖ = 1 := by
  have h : (fun i => x i / (‖x‖ : ℂ)) = ((‖x‖ : ℂ)⁻¹) • x := by
    ext i
    simp only [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rw [h,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- On a subsequence, a single positive weight exposes both the leading
monomial face and the support of the normalized coordinates. -/
theorem exists_joint_newton_face_coordinate_limit [Nonempty ι]
    (f : MvPolynomial ι ℂ) (x : ℕ → ι → ℂ) (hx : Tendsto x atTop (𝓝 0))
    (htorus : ∀ n i, x n i ≠ 0) (hs : ∀ n, 0 < monomialScale f (x n)) :
    ∃ (φ : ℕ → ℕ) (v : f.support → ℂ) (u : ι → ℂ) (a₀ : f.support) (i₀ : ι) (w : ι → ℝ) (y : ι → ℂ),
      StrictMono φ ∧ (∀ a : f.support, Tendsto (fun n => monomialValue (x (φ n)) a /
        (monomialScale f (x (φ n)) : ℂ)) atTop (𝓝 (v a))) ∧
      (∀ i, Tendsto (fun n => x (φ n) i / (‖x (φ n)‖ : ℂ)) atTop (𝓝 (u i))) ∧
      v a₀ ≠ 0 ∧ u i₀ ≠ 0 ∧ (∀ i, 0 < w i) ∧ (∀ i, y i ≠ 0) ∧
      (∀ a : f.support, v a = 0 → Finsupp.weight w a₀.val < Finsupp.weight w a.val) ∧
      (∀ a : f.support, v a ≠ 0 → Finsupp.weight w a.val = Finsupp.weight w a₀.val ∧
        v a / v a₀ = monomialValue y a / monomialValue y a₀) ∧
      (∀ i, u i = 0 → w i₀ < w i) ∧ (∀ i, u i ≠ 0 → w i = w i₀) := by
  classical
  obtain ⟨φ,v,a₀,_,_,hφ,hv,ha₀,_,_,_,_⟩ := exists_normalized_monomial_face_limit f x hx htorus hs
  let C := (ι → ℂ) × (ι → ℂ)
  let U (n : ℕ) (i : ι) := x (φ n) i / (‖x (φ n)‖ : ℂ)
  let z (n : ℕ) : C := (U n, fun i => unitPhase (x (φ n) i))
  have hnorm (n : ℕ) : ‖U n‖ = 1 := by
    let i : ι := Classical.choice inferInstance
    exact normalizedCoordinates_norm (fun h => htorus (φ n) i (congrFun h i))
  have hclosed (n : ℕ) : z n ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    exact ⟨(hnorm n).le,(pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      (fun i => (norm_unitPhase (htorus (φ n) i)).le)⟩
  obtain ⟨z₀,_,ψ,hψ,hz⟩ := (isCompact_closedBall (0 : C) 1).tendsto_subseq hclosed
  let u := z₀.1
  have hu : Tendsto (U ∘ ψ) atTop (𝓝 u) := (continuous_fst.tendsto z₀).comp hz
  have hu₀ : ‖u‖ = 1 := tendsto_nhds_unique hu.norm
    (tendsto_const_nhds.congr fun n => (hnorm (ψ n)).symm)
  obtain ⟨i₀,hi₀⟩ : ∃ i, u i ≠ 0 := by
    by_contra h
    push Not at h
    rw [show u = 0 from funext h,norm_zero] at hu₀
    exact zero_ne_one hu₀
  let χ := φ ∘ ψ
  have hχ : StrictMono χ := hφ.comp hψ
  have hU (i : ι) : Tendsto (fun n => U (ψ n) i) atTop (𝓝 (u i)) := tendsto_pi_nhds.mp hu i
  have hP (i : ι) : Tendsto (fun n => unitPhase (x (χ n) i)) atTop (𝓝 (z₀.2 i)) :=
    tendsto_pi_nhds.mp ((continuous_snd.tendsto z₀).comp hz) i
  have hX : Tendsto (x ∘ χ) atTop (𝓝 0) := hx.comp hχ.tendsto_atTop
  have htor (n : ℕ) (i : ι) : x (χ n) i ≠ 0 := htorus (χ n) i
  let exponent (a : f.support × ι) : ι →₀ ℕ := a.1.val + Finsupp.single a.2 1
  let ratio (a : f.support × ι) := (v a.1 / v a₀) * (u a.2 / u i₀)
  have hR (a : f.support × ι) : Tendsto (fun n =>
      monomialValue (x (χ n)) (exponent a) / monomialValue (x (χ n)) (exponent (a₀,i₀)))
      atTop (𝓝 (ratio a)) := by
    have hV (b : f.support) := (hv b).comp hψ.tendsto_atTop
    apply (((hV a.1).div (hV a₀) ha₀).mul ((hU a.2).div (hU i₀) hi₀)).congr
    intro n
    change (monomialValue (x (χ n)) a.1 / (monomialScale f (x (χ n)) : ℂ)) /
      (monomialValue (x (χ n)) a₀ / (monomialScale f (x (χ n)) : ℂ)) *
      ((x (χ n) a.2 / (‖x (χ n)‖ : ℂ)) / (x (χ n) i₀ / (‖x (χ n)‖ : ℂ))) = _
    have hX₀ : x (χ n) ≠ 0 := fun h => htor n i₀ (congrFun h i₀)
    rw [div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr (hs _).ne'),
      div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hX₀))]
    simp only [exponent,monomialValue_add,monomialValue_coordinate,mul_div_mul_comm]
  obtain ⟨w,y,hw,hy,hout,hface⟩ := monomial_ratio_limits_expose_face exponent (a₀,i₀)
    (x ∘ χ) hX htor ratio hR z₀.2 hP
  refine ⟨χ,v,u,a₀,i₀,w,y,hχ,fun a => (hv a).comp hψ.tendsto_atTop,hU,
    ha₀,hi₀,hw,hy,?_,?_,?_,?_⟩
  · intro a ha
    have := hout (a,i₀) (by simp [ratio,ha])
    simpa only [exponent,map_add,Finsupp.weight_single,one_nsmul,add_lt_add_iff_right] using this
  · intro a ha
    have ht := hface (a,i₀) (by simp [ratio,ha,ha₀,hi₀])
    refine ⟨?_,?_⟩
    · simpa only [exponent,map_add,Finsupp.weight_single,one_nsmul,add_right_cancel_iff] using ht.1
    · simpa only [ratio,div_self hi₀,mul_one,exponent,monomialValue_add,monomialValue_coordinate,
        mul_div_mul_right _ _ (hy i₀)] using ht.2
  · intro i hi
    have := hout (a₀,i) (by simp [ratio,hi])
    simpa only [exponent,map_add,Finsupp.weight_single,one_nsmul,add_lt_add_iff_left] using this
  · intro i hi
    have := (hface (a₀,i) (by simp [ratio,ha₀,hi,hi₀])).1
    simpa only [exponent,map_add,Finsupp.weight_single,one_nsmul,add_left_cancel_iff] using this

#print axioms exists_joint_newton_face_coordinate_limit

end

end Mumford.Cubic
