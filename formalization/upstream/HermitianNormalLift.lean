import Mathlib.Analysis.Complex.Basic

/-! Right inversion of a nonzero complex covector with a norm bound. -/

namespace Mumford.Cubic

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The solution in the Hermitian normal line to the covector. -/
def hermitianNormalLift (g : ι → ℂ) (a : ℂ) : ι → ℂ :=
  fun i => (a / ((∑ j, ‖g j‖ ^ 2 : ℝ) : ℂ)) * star (g i)

private theorem pi_norm_sq_le_sum (g : ι → ℂ) :
    ‖g‖ ^ 2 ≤ ∑ j, ‖g j‖ ^ 2 := by
  classical
  let A : ℝ := ∑ j, ‖g j‖ ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg : ‖g‖ ≤ Real.sqrt A := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg A)).2
    intro i
    have hi : ‖g i‖ ^ 2 ≤ A := Finset.single_le_sum (f := fun j => ‖g j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [Real.sq_sqrt hA,Real.sqrt_nonneg A,norm_nonneg (g i)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hg 2).trans_eq (Real.sq_sqrt hA)

/-- The derivative in the normal lift is the prescribed complex scalar. -/
theorem hermitianNormalLift_pairing (g : ι → ℂ) (a : ℂ) (hg : g ≠ 0) :
    (∑ i, hermitianNormalLift g a i * g i) = a := by
  classical
  let A : ℝ := ∑ j, ‖g j‖ ^ 2
  have hA : 0 < A := (sq_pos_of_pos (norm_pos_iff.mpr hg)).trans_le (pi_norm_sq_le_sum g)
  have h (z : ℂ) : star z * z = (‖z‖ : ℂ) ^ 2 :=
    (mul_comm _ _).trans (Complex.mul_conj' z)
  simp only [hermitianNormalLift,mul_assoc,h,← Complex.ofReal_pow,← Finset.mul_sum,← Complex.ofReal_sum]
  exact div_mul_cancel₀ a (Complex.ofReal_ne_zero.mpr hA.ne')

/-- The sup norm of a normal lift is bounded by the prescribed scalar
divided by the sup norm of the covector. -/
theorem hermitianNormalLift_norm_le (g : ι → ℂ) (a : ℂ) (hg : g ≠ 0) :
    ‖hermitianNormalLift g a‖ ≤ ‖a‖ / ‖g‖ := by
  classical
  let A : ℝ := ∑ j, ‖g j‖ ^ 2
  have hG : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hA : 0 < A := (sq_pos_of_pos hG).trans_le (pi_norm_sq_le_sum g)
  apply (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hG.le)).2
  intro i
  simp only [hermitianNormalLift,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,norm_star]
  change (‖a‖ / |A|) * ‖g i‖ ≤ ‖a‖ / ‖g‖
  rw [abs_of_pos hA]
  calc
    _ ≤ (‖a‖ / A) * ‖g‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm g i)
      (div_nonneg (norm_nonneg _) hA.le)
    _ ≤ ‖a‖ / ‖g‖ := by
      apply (le_div_iff₀ hG).2
      calc
        _ = ‖a‖ * (‖g‖ ^ 2 / A) := by ring
        _ ≤ ‖a‖ := mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hA).2 (pi_norm_sq_le_sum g))

#print axioms hermitianNormalLift_pairing
#print axioms hermitianNormalLift_norm_le

end
end Mumford.Cubic
