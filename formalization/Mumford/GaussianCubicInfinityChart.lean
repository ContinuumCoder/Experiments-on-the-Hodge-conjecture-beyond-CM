import Mumford.CubicBranchConfiguration

/-! The marked Gaussian open lies in a single base chart of the
compact cubic after normalizing the first incidence coordinate. -/

namespace Mumford.GaussianCubicInfinityChart

open Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open scoped BigOperators

variable {K : Type*} [Field K] (C : PlaneRows K)

def evalRow (j : Fin 4) (v : Fin 4 → K) : K :=
  ∑ i, C.entries j i * v i

/-- The four first incidence coordinates in the chart \(a=1\). -/
def infinityIncidence (k b f s : K) : Fin 4 → K :=
  ![s - 1, b, infinityLinear (uCoefficients C) k 1 b f s,
    infinityLinear vCoefficients k 1 b f s]

private theorem infinityLinear_U (k b f s : K) :
    infinityLinear (uCoefficients C) k 1 b f s =
    (-(C.entries 1 0 + C.entries 1 3 * k) / C.entries 1 2) * s +
      (C.entries 0 0 - C.entries 0 1 * b - C.entries 0 3 * f) / C.entries 0 2 := by
  simp only [infinityLinear, uCoefficients, div_eq_mul_inv]
  ring

private theorem infinityLinear_V (k b f s : K) :
    infinityLinear (vCoefficients (R := K)) k 1 b f s = f + k * s := by
  simp [infinityLinear, vCoefficients]

private theorem infinity_evalRow_remaining (j : Fin 4) (k b f s : K) :
    evalRow C j (infinityIncidence C k b f s) =
      infinityLinear (jCoefficients C j) k 1 b f s := by
  simp only [evalRow, Fin.sum_univ_four, infinityIncidence, Matrix.cons_val,
    infinityLinear_U, infinityLinear_V, infinityLinear, jCoefficients, uCoefficients, vCoefficients, div_eq_mul_inv]
  ring

private theorem infinity_evalRow_fifth (h : C.entries 0 2 ≠ 0) (k b f s lambdaValue : K) :
    evalRow C 0 (infinityIncidence C k b f s) =
      ((coefficients C lambdaValue).a5 * k + (coefficients C lambdaValue).a5Base) * s := by
  rw [infinity_evalRow_remaining]
  simp only [infinityLinear, jCoefficients, coefficients, uCoefficients]
  field_simp
  ring

private theorem infinity_evalRow_sixth (h : C.entries 1 2 ≠ 0) (k b f s : K) :
    evalRow C 1 (infinityIncidence C k b f s) =
      infinityLinear (a6Coefficients C) k 1 b f s := by
  rw [infinity_evalRow_remaining]
  simp only [infinityLinear, jCoefficients, a6Coefficients, uCoefficients]
  field_simp
  ring

/-- The divisor equation on the chart \(a\ne0\) has the original
incidence products after cancelling exactly one \(s\) and one \(s-1\). -/
theorem infinityEquation_incidence (h₀ : C.entries 0 2 ≠ 0) (h₁ : C.entries 1 2 ≠ 0)
    (k b f s lambdaValue z : K) :
    let v := infinityIncidence C k b f s
    s * (s - 1) * infinityEquation (coefficients C lambdaValue) k 1 b f s z =
      s * (s - 1) * z ^ 2 -
        (lambdaValue * (∏ i, v i) * s + (∏ i, evalRow C i v) * (s - 1)) := by
  dsimp only
  rw [Fin.prod_univ_four, Fin.prod_univ_four,
    infinity_evalRow_fifth C h₀ k b f s lambdaValue, infinity_evalRow_sixth C h₁ k b f s,
    infinity_evalRow_remaining C (2 : Fin 4) k b f s, infinity_evalRow_remaining C (3 : Fin 4) k b f s]
  simp only [infinityIncidence, Matrix.cons_val, infinityEquation, coefficients]
  ring

def determinantRatio : K := C.entries 0 3 / C.entries 0 2 - C.entries 1 3 / C.entries 1 2

/-- Recover \(e/a\) without dividing by \(e\). The denominators are the
marked parameters \(a,s,s-1\) and the incidence determinant. -/
def recoverInfinityBase (v : Fin 4 → K) (s : K) : K :=
  let a := v 0 / (s - 1)
  let b := v 1 / a
  let w := v 3 / a
  (v 2 / a + C.entries 1 0 / C.entries 1 2 * s -
    (C.entries 0 0 - C.entries 0 1 * b - C.entries 0 3 * w) / C.entries 0 2) /
    (s * determinantRatio C)

def recoverInfinityFibre (v : Fin 4 → K) (s : K) : K :=
  v 3 / (v 0 / (s - 1)) - recoverInfinityBase C v s * s

theorem infinityIncidence_recover (v : Fin 4 → K) (s : K) (h₀ : v 0 ≠ 0)
    (hs : s ≠ 0) (hs₁ : s ≠ 1) (hdet : determinantRatio C ≠ 0) :
    let a := v 0 / (s - 1)
    infinityIncidence C (recoverInfinityBase C v s) (v 1 / a) (recoverInfinityFibre C v s) s =
      fun i => v i / a := by
  let a := v 0 / (s - 1)
  let b := v 1 / a
  let u := v 2 / a
  let w := v 3 / a
  let k := recoverInfinityBase C v s
  let f := recoverInfinityFibre C v s
  have ha : a ≠ 0 := div_ne_zero h₀ (sub_ne_zero.mpr hs₁)
  have hK : k * (s * determinantRatio C) =
      u + C.entries 1 0 / C.entries 1 2 * s -
        (C.entries 0 0 - C.entries 0 1 * b - C.entries 0 3 * w) / C.entries 0 2 :=
    (div_mul_cancel₀ _ (mul_ne_zero hs hdet))
  have hF : f = w - k * s := rfl
  funext i
  change infinityIncidence C k b f s i = _
  fin_cases i
  · change s - 1 = v 0 / a
    symm
    apply (div_eq_iff ha).mpr
    exact ((mul_comm _ _).trans (div_mul_cancel₀ _ (sub_ne_zero.mpr hs₁))).symm
  · rfl
  · change infinityLinear (uCoefficients C) k 1 b f s = u
    rw [infinityLinear_U, hF]
    calc
      _ = k * (s * determinantRatio C) - C.entries 1 0 / C.entries 1 2 * s +
          (C.entries 0 0 - C.entries 0 1 * b - C.entries 0 3 * w) / C.entries 0 2 := by
        simp only [determinantRatio, div_eq_mul_inv]
        ring
      _ = _ := by rw [hK]; ring
  · change infinityLinear (vCoefficients (R := K)) k 1 b f s = w
    rw [infinityLinear_V, hF]
    ring

/-- The determinant also certifies uniqueness of the three affine
coordinates recovered from a normalized incidence vector. -/
theorem infinityIncidence_injective (s : K) (hs : s ≠ 0) (hdet : determinantRatio C ≠ 0) :
    Function.Injective (fun w : K × K × K => infinityIncidence C w.1 w.2.1 w.2.2 s) := by
  rintro ⟨k, b, f⟩ ⟨k', b', f'⟩ h
  have hb : b = b' := congrFun h 1
  subst b'
  have hV : f + k * s = f' + k' * s := by
    have hv := congrFun h 3
    change infinityLinear (vCoefficients (R := K)) k 1 b f s =
      infinityLinear (vCoefficients (R := K)) k' 1 b f' s at hv
    simpa only [infinityLinear_V] using hv
  have hf : f = f' + (k' - k) * s := by linear_combination hV
  have hU : infinityLinear (uCoefficients C) k 1 b f s =
      infinityLinear (uCoefficients C) k' 1 b f' s := congrFun h 2
  have hK : (k - k') * s * determinantRatio C = 0 := by
    rw [infinityLinear_U, infinityLinear_U, hf] at hU
    simp only [determinantRatio, div_eq_mul_inv] at *
    linear_combination hU
  have hk : k = k' := sub_eq_zero.mp
    ((mul_eq_zero.mp ((mul_eq_zero.mp hK).resolve_right hdet)).resolve_right hs)
  subst k'
  exact Prod.ext rfl (Prod.ext rfl ((add_right_cancel hV)))

/-- The ordered witness configuration (0,ldots,7) satisfies all
three coefficient conditions for this chart. -/
theorem witness_coefficients [CharZero K] :
    let A := branchPlaneRows (Mumford.Cubic.witnessPoint K)
    A.entries 0 2 ≠ 0 ∧ A.entries 1 2 ≠ 0 ∧ determinantRatio A ≠ 0 := by
  rw [branchPlaneRows_witness]
  norm_num [Mumford.CubicPlaneConfiguration.witnessRows, determinantRatio]

#print axioms infinityEquation_incidence
#print axioms infinityIncidence_recover
#print axioms infinityIncidence_injective
#print axioms witness_coefficients

end Mumford.GaussianCubicInfinityChart
