import Mathlib.FieldTheory.RatFunc.Basic

/-! A nonsingular conic with an affine point has a rational parameter
given by the slope through that point. -/

namespace Mumford

open scoped Polynomial

noncomputable section

variable {k : Type*} [Field k] [CharZero k]

/-- The two rational functions give a point on the conic over the field
of slopes. Its first coordinate differs from that of the marked point,
and its slope is the original parameter. -/
theorem conic_exists_rationalParameter
    (a b c x₀ y₀ : k) (h₀ : y₀^2 = a*x₀^2 + b*x₀ + c)
    (hΔ : b^2-4*a*c ≠ 0) :
    ∃ x y : RatFunc k,
      y^2 = algebraMap k (RatFunc k) a * x^2 + algebraMap k (RatFunc k) b * x + algebraMap k (RatFunc k) c ∧
      x ≠ algebraMap k (RatFunc k) x₀ ∧
      (y-algebraMap k (RatFunc k) y₀) / (x-algebraMap k (RatFunc k) x₀) =
        algebraMap k[X] (RatFunc k) Polynomial.X := by
  let f := algebraMap k (RatFunc k)
  let j := algebraMap k[X] (RatFunc k)
  let T := j Polynomial.X
  let A := f a
  let B := f b
  let C := f c
  let X₀ := f x₀
  let Y₀ := f y₀
  have hC (u : k) : j (Polynomial.C u) = f u :=
    (IsScalarTower.algebraMap_apply k k[X] (RatFunc k) u).symm
  have hDen : T^2-A ≠ 0 := by
    have h : (Polynomial.X ^ 2 - Polynomial.C a : k[X]) ≠ 0 :=
      (Polynomial.monic_X_pow_sub_C a (by decide)).ne_zero
    have h' : j (Polynomial.X ^ 2 - Polynomial.C a) ≠ 0 := RatFunc.algebraMap_ne_zero h
    rw [map_sub, map_pow, hC] at h'
    exact h'
  have hNum : 2*A*X₀+B-2*Y₀*T ≠ 0 := by
    let N : k[X] := Polynomial.C (2*a*x₀+b) - Polynomial.C (2*y₀)*Polynomial.X
    have hN : N ≠ 0 := by
      intro h
      have hA := congrArg (fun P : k[X] => P.coeff 0) h
      have hY := congrArg (fun P : k[X] => P.coeff 1) h
      have hB : 2*a*x₀+b = 0 := by simpa [N, Polynomial.coeff_C_mul, Polynomial.coeff_X] using hA
      have hy : 2*y₀ = 0 := by simpa [N, Polynomial.coeff_C_mul, Polynomial.coeff_X] using hY
      have hY₀ : y₀ = 0 := (mul_eq_zero.mp hy).resolve_left (by norm_num)
      apply hΔ
      have hb : b = - (2*a*x₀) := by linear_combination hB
      have hc : c = a*x₀^2 := by
        rw [hY₀, hb] at h₀
        linear_combination -h₀
      rw [hb, hc]
      ring
    have h' : j N ≠ 0 := RatFunc.algebraMap_ne_zero hN
    simp only [N, map_sub, map_mul, hC, map_add, map_ofNat] at h'
    exact h'
  let u := (2*A*X₀+B-2*Y₀*T)/(T^2-A)
  have hu : u ≠ 0 := div_ne_zero hNum hDen
  have hu' : u * (T^2-A) = 2*A*X₀+B-2*Y₀*T := div_mul_cancel₀ _ hDen
  have h₀' : Y₀^2 = A*X₀^2 + B*X₀ + C := by
    simpa only [A, B, C, X₀, Y₀, map_add, map_mul, map_pow] using congrArg f h₀
  refine ⟨X₀+u, Y₀+T*u, ?_, ?_, ?_⟩
  · change (Y₀+T*u)^2 = A*(X₀+u)^2 + B*(X₀+u)+C
    linear_combination h₀' + u*hu'
  · exact fun h => hu (by linear_combination h)
  · change ((Y₀+T*u)-Y₀)/((X₀+u)-X₀) = T
    rw [add_sub_cancel_left, add_sub_cancel_left, mul_div_cancel_right₀ _ hu]

#print axioms conic_exists_rationalParameter

end
end Mumford
