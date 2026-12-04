import Mumford.FactorGauge

/-! # Descent of factor gauges along a field embedding -/

namespace Mumford.FactorGauge

variable {K L : Type*} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]

/-- A nonzero matrix over the smaller field that splits into three
degree-one factors over an extension already splits over the smaller field. -/
theorem weightOneGauge_descends (f : K →ₐ[ℚ] L)
    (T : Matrix WeightOneWord WeightOneWord K) (hT : T ≠ 0) (M : Fin 3 → FactorMatrix L)
    (h : T.map f = weightOneGauge M) : ∃ N : Fin 3 → FactorMatrix K, T = weightOneGauge N := by
  have hnonzero : ∃ a b, T a b ≠ 0 := by
    by_contra! hz
    apply hT
    ext a b
    exact hz a b
  obtain ⟨a, b, hab⟩ := hnonzero
  let t := T a b
  let S (j : Fin 3) (x y : Bool) : K := T (Function.update a j x) (Function.update b j y)
  let N : Fin 3 → FactorMatrix K :=
    ![Matrix.of (S 0), Matrix.of (fun x y => S 1 x y / t), Matrix.of (fun x y => S 2 x y / t)]
  have he (x y : WeightOneWord) : f (T x y) =
      M 0 (x 0) (y 0) * M 1 (x 1) (y 1) * M 2 (x 2) (y 2) := by
    have hx := congrArg (fun U : Matrix WeightOneWord WeightOneWord L => U x y) h
    simpa only [Matrix.map_apply, weightOneGauge, Fin.prod_univ_three] using hx
  have h₀ (x y : Bool) : f (S 0 x y) = M 0 x y * M 1 (a 1) (b 1) * M 2 (a 2) (b 2) := by
    simpa [S, Function.update] using he (Function.update a 0 x) (Function.update b 0 y)
  have h₁ (x y : Bool) : f (S 1 x y) = M 0 (a 0) (b 0) * M 1 x y * M 2 (a 2) (b 2) := by
    simpa [S, Function.update] using he (Function.update a 1 x) (Function.update b 1 y)
  have h₂ (x y : Bool) : f (S 2 x y) = M 0 (a 0) (b 0) * M 1 (a 1) (b 1) * M 2 x y := by
    simpa [S, Function.update] using he (Function.update a 2 x) (Function.update b 2 y)
  refine ⟨N, ?_⟩
  ext x y
  have hprod : T x y * t ^ 2 = S 0 (x 0) (y 0) * S 1 (x 1) (y 1) * S 2 (x 2) (y 2) := by
    apply f.injective
    simp only [map_mul, map_pow]
    change f (T x y) * f (T a b) ^ 2 =
      f (S 0 (x 0) (y 0)) * f (S 1 (x 1) (y 1)) * f (S 2 (x 2) (y 2))
    rw [he x y, he a b, h₀, h₁, h₂]
    ring
  change T x y = ∏ j : Fin 3, N j (x j) (y j)
  rw [Fin.prod_univ_three]
  change T x y = S 0 (x 0) (y 0) * (S 1 (x 1) (y 1) / t) * (S 2 (x 2) (y 2) / t)
  calc
    _ = (T x y * t ^ 2) / t ^ 2 := (mul_div_cancel_right₀ _ (pow_ne_zero _ hab)).symm
    _ = _ := by
      rw [hprod]
      field_simp [show t ≠ 0 from hab]

#print axioms weightOneGauge_descends

end Mumford.FactorGauge
