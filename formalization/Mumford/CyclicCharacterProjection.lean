import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Submodule.Basic

/-! Averaging a cyclic action and commuting the average with an
equivariant linear map. -/

namespace Mumford.CyclicPeriodField

open Module

section

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def cyclicCharacterProjection (n : ℕ) (a : K) (T : End K V) (v : V) : V :=
  (n:K)⁻¹ • ∑ j ∈ Finset.range n, a^j • (T^j) v

theorem cyclicCharacterProjection_eigen (n : ℕ) (a : K) (T : End K V) (v : V)
    (ha : a^n = 1) (hT : T^n = 1) (ha₀ : a ≠ 0) :
    T (cyclicCharacterProjection n a T v) = a⁻¹ • cyclicCharacterProjection n a T v := by
  let f (j : ℕ) := a^j • (T^j) v
  have hEnds : f n = f 0 := by simp [f,ha,hT]
  have hShift : (∑ j ∈ Finset.range n, f (j+1)) = ∑ j ∈ Finset.range n, f j := by
    have hl := Finset.sum_range_succ f n
    have hr := Finset.sum_range_succ' f n
    rw [hEnds] at hl
    exact add_right_cancel (hr.symm.trans hl)
  have hSmul : a • T (∑ j ∈ Finset.range n, f j) = ∑ j ∈ Finset.range n, f j := by
    rw [map_sum,Finset.smul_sum,← hShift]
    apply Finset.sum_congr rfl
    intro j _
    simp only [f,map_smul,smul_smul,pow_succ',End.mul_apply]
  have hSmul' : T (∑ j ∈ Finset.range n, f j) = a⁻¹ • ∑ j ∈ Finset.range n, f j := by
    calc
      _ = a⁻¹ • (a • T (∑ j ∈ Finset.range n, f j)) := (inv_smul_smul₀ ha₀ _).symm
      _ = _ := congrArg (a⁻¹ • ·) hSmul
  change T ((n : K)⁻¹ • ∑ j ∈ Finset.range n, f j) = a⁻¹ • ((n : K)⁻¹ • ∑ j ∈ Finset.range n, f j)
  rw [map_smul,hSmul',smul_comm]

theorem cyclicCharacterProjection_keeps_eigen (n : ℕ) (a : K) (T : End K V) (v : V)
    (hn : (n:K) ≠ 0) (ha : a ≠ 0) (hv : T v = a⁻¹ • v) :
    cyclicCharacterProjection n a T v = v := by
  have hPow (j : ℕ) : (T^j) v = (a⁻¹)^j • v := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',End.mul_apply,ih,map_smul,hv,smul_smul,mul_comm,pow_succ']
  have h (j : ℕ) : a^j • (T^j) v = v := by
    rw [hPow,smul_smul,←mul_pow,mul_inv_cancel₀ ha,one_pow,one_smul]
  rw [cyclicCharacterProjection]
  simp only [h,Finset.sum_const,Finset.card_range,← Nat.cast_smul_eq_nsmul K,inv_smul_smul₀ hn]

theorem map_cyclicCharacterProjection (n : ℕ) (a : K) (T : End K V) (S : End K W)
    (f : V →ₗ[K] W) (hf : ∀ v, f (T v) = S (f v)) (v : V) :
    f (cyclicCharacterProjection n a T v) = cyclicCharacterProjection n a S (f v) := by
  have h (j : ℕ) : f ((T^j) v) = (S^j) (f v) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,hf,ih]
  simp only [cyclicCharacterProjection,map_smul,map_sum,h]

#print axioms cyclicCharacterProjection_eigen
#print axioms cyclicCharacterProjection_keeps_eigen
#print axioms map_cyclicCharacterProjection

end

end Mumford.CyclicPeriodField
