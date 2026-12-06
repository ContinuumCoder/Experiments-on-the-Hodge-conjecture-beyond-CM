import Mumford.MumfordSevenGaussianGram
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-! The real split place of the conductor-seven quaternion presentation. -/

namespace Mumford.QuaternionHodgeStructure

open Module

variable {F : Type} [Field F] [NumberField F] [Algebra ℚ F] [NumberField.IsTotallyReal F]

private theorem positive_seventh_root_unique {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxRoot : x^3 + x^2 - 2*x - 1 = 0) (hyRoot : y^3 + y^2 - 2*y - 1 = 0) : x = y := by
  have above_one {u : ℝ} (hu : 0 < u) (hRoot : u^3 + u^2 - 2*u - 1 = 0) : 1 < u := by
    by_contra! h
    have h₂ : u^2 ≤ u := by
      nlinarith [mul_nonneg hu.le (sub_nonneg.mpr h)]
    have h₃ : u^3 ≤ u^2 := by
      simpa only [pow_succ,pow_one,pow_zero,one_mul] using mul_le_mul_of_nonneg_right h₂ hu.le
    linarith
  have hCoeff : 0 < x^2 + x*y + y^2 + x + y - 2 := by
    nlinarith [sq_nonneg x,sq_nonneg y,mul_pos hx hy,above_one hx hxRoot,above_one hy hyRoot]
  have hProd : (x-y)*(x^2 + x*y + y^2 + x + y - 2) = 0 := by
    linear_combination hxRoot - hyRoot
  exact sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_right hCoeff.ne')

/-- The conductor-seven generator selects the unique real split
embedding of the quaternion presentation with that parameter. -/
theorem exists_positive_seventh_embedding (μ : F) (e : Basis (Fin 3) ℚ F)
    (he : ∀ j, e j = μ ^ j.val) (hμ : μ ^ 3 + μ ^ 2 - 2 * μ - 1 = 0)
    (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) :
    ∃ i, 0 < (labels i μ).re ∧ ∀ j, j ≠ i → (labels j μ).re < 0 := by
  let x (i : Fin 3) := (labels i μ).re
  have hX (i : Fin 3) : (x i : ℂ) = labels i μ := by
    have hreal := NumberField.IsTotallyReal.complexEmbedding_isReal (labels i).toRingHom
    have him := congrArg Complex.im (RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp hreal) μ)
    change -(labels i μ).im = (labels i μ).im at him
    apply Complex.ext
    · simp [x]
    · simp only [Complex.ofReal_im]
      linarith
  have hRoot (i : Fin 3) : x i ^ 3 + x i ^ 2 - 2 * x i - 1 = 0 := by
    apply Complex.ofReal_injective
    push_cast
    rw [hX]
    have h := congrArg (labels i) hμ
    simpa only [map_sub,map_add,map_pow,map_mul,map_ofNat,map_one,map_zero] using h
  have hNZ (i : Fin 3) : x i ≠ 0 := by
    intro h
    have h₀ := hRoot i
    rw [h] at h₀
    norm_num at h₀
  have hInjective : Function.Injective x := by
    intro i j hij
    apply labels.injective
    have hμeq : labels i μ = labels j μ := (hX i).symm.trans (hij ▸ hX j)
    have hLin : (labels i).toLinearMap = (labels j).toLinearMap := by
      apply e.ext
      intro k
      change labels i (e k) = labels j (e k)
      rw [he,map_pow,map_pow,hμeq]
    exact AlgHom.ext fun y => DFunLike.congr_fun hLin y
  have hprod : ∏ i, x i = 1 := by
    apply Complex.ofReal_injective
    push_cast
    simp_rw [hX]
    calc
      _ = ∏ φ : F →ₐ[ℚ] ℂ, φ μ := Equiv.prod_comp labels (fun φ => φ μ)
      _ = 1 := by
        rw [← Algebra.norm_eq_prod_embeddings (K := ℚ) (E := ℂ),
          Mumford.SevenGaussianGram.norm_seventh_cubic_eq_one μ e he hμ,map_one]
  obtain ⟨i,hi⟩ : ∃ i, 0 < x i := by
    by_contra! h
    have hneg (i : Fin 3) : x i < 0 := lt_of_le_of_ne (h i) (hNZ i)
    have h₀ := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (hneg 0) (hneg 1)) (hneg 2)
    rw [Fin.prod_univ_three] at hprod
    linarith
  refine ⟨i,hi,fun j hj => lt_of_le_of_ne (le_of_not_gt ?_) (hNZ j)⟩
  intro hp
  exact hj (hInjective (positive_seventh_root_unique hp hi (hRoot j) (hRoot i)))

#print axioms exists_positive_seventh_embedding

end Mumford.QuaternionHodgeStructure
