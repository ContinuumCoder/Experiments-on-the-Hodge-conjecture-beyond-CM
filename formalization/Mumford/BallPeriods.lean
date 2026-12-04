import Mumford.HermitianReflection
import Mathlib.Analysis.Real.Sqrt

/-! # Transitivity on the marked period ball

An affine coordinate in the ball gives a normalized positive vector.
Reflection in its sum with the reference vector takes the reference
line to that point. Two such reflections move between any two points.
-/

namespace Mumford.BallPeriods

noncomputable section

open Matrix Mumford.HermitianReflection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Index (ι : Type*) := Unit ⊕ ι

def signature : Index ι → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

def signatureMatrix : Matrix (Index ι) (Index ι) ℂ := diagonal fun i => (signature i : ℂ)

def reference : Index ι → ℂ := Pi.single (.inl ()) 1

def liftAffine (w : ι → ℂ) : Index ι → ℂ := Sum.elim (fun _ => 1) w

def radiusSq (w : ι → ℂ) : ℝ := ∑ i, Complex.normSq (w i)

def normalization (w : ι → ℂ) : ℝ := (Real.sqrt (1 - radiusSq w))⁻¹

def normalized (w : ι → ℂ) : Index ι → ℂ := (normalization w : ℂ) • liftAffine w

omit [DecidableEq ι] in
theorem normalization_pos (w : ι → ℂ) (hw : radiusSq w < 1) : 0 < normalization w :=
  inv_pos.mpr (Real.sqrt_pos.2 (sub_pos.2 hw))

theorem reference_form (v : Index ι → ℂ) : form signature reference v = v (.inl ()) := by
  rw [form, Fintype.sum_sum_type]
  simp [reference, signature]

omit [DecidableEq ι] in
theorem form_liftAffine (w : ι → ℂ) : form signature (liftAffine w) (liftAffine w) = (1 - radiusSq w : ℝ) := by
  have h (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := (mul_comm _ _).trans (Complex.mul_conj z)
  rw [form, Fintype.sum_sum_type]
  simp only [signature, liftAffine, Sum.elim_inl, Sum.elim_inr, Complex.ofReal_one, star_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul, Complex.ofReal_neg, mul_neg, mul_one,
    neg_mul, h, Finset.sum_neg_distrib, radiusSq, sub_eq_add_neg, Complex.ofReal_add, Complex.ofReal_sum]

omit [DecidableEq ι] in
theorem form_normalized (w : ι → ℂ) (hw : radiusSq w < 1) : form signature (normalized w) (normalized w) = 1 := by
  let s := Real.sqrt (1 - radiusSq w)
  have hs : s ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 hw)).ne'
  have hsq : s * s = 1 - radiusSq w := Real.mul_self_sqrt (sub_pos.2 hw).le
  have hsstar : star (↑(normalization w) : ℂ) = ↑(normalization w) := by simp
  rw [normalized, form_smul_left, form_smul_right, form_liftAffine]
  rw [hsstar]
  change (↑(s⁻¹) : ℂ) * ((↑(s⁻¹) : ℂ) * ((1 - radiusSq w : ℝ) : ℂ)) = 1
  rw [← hsq, Complex.ofReal_mul, Complex.ofReal_inv]
  field_simp [Complex.ofReal_ne_zero.mpr hs]

private theorem normalized_reference (w : ι → ℂ) : form signature reference (normalized w) = (normalization w : ℂ) := by
  rw [reference_form]
  simp [normalized, liftAffine]

private theorem normalized_reference' (w : ι → ℂ) : form signature (normalized w) reference = (normalization w : ℂ) := by
  rw [← form_swap_star, normalized_reference]
  simp

private theorem reference_self : form signature (reference : Index ι → ℂ) reference = 1 := by
  rw [reference_form]
  simp [reference]

def reflectionAt (w : ι → ℂ) : Matrix (Index ι) (Index ι) ℂ := reflectionMatrix signature (reference + normalized w)

private theorem reference_plus_self (w : ι → ℂ) (hw : radiusSq w < 1) :
    form signature (reference + normalized w) (reference + normalized w) = 2 * (1 + (normalization w : ℂ)) := by
  simp only [form_add_left, form_add_right, reference_self, normalized_reference, normalized_reference', form_normalized _ hw]
  ring

private theorem reference_plus_self_ne (w : ι → ℂ) (hw : radiusSq w < 1) :
    form signature (reference + normalized w) (reference + normalized w) ≠ 0 := by
  rw [reference_plus_self w hw]
  apply mul_ne_zero two_ne_zero
  exact_mod_cast (by linarith [normalization_pos w hw] : (1 + normalization w) ≠ 0)

theorem reflectionAt_unitary (w : ι → ℂ) (hw : radiusSq w < 1) :
    star (reflectionAt w) * signatureMatrix * reflectionAt w = signatureMatrix :=
  reflectionMatrix_unitary _ _ (reference_plus_self_ne w hw)

theorem reflectionAt_reference (w : ι → ℂ) (hw : radiusSq w < 1) :
    (reflectionAt w).mulVec reference = -normalized w := by
  have hd : 2 * (1 + (normalization w : ℂ)) ≠ 0 := by
    rw [← reference_plus_self w hw]
    exact reference_plus_self_ne w hw
  rw [reflectionAt, reflectionMatrix_mulVec, reflect, form_add_left, reference_self,
    normalized_reference', reference_plus_self w hw, div_self hd]
  simp

theorem reflectionAt_reverse (w : ι → ℂ) (hw : radiusSq w < 1) :
    (reflectionAt w).mulVec (normalized w) = -reference := by
  have h := reflect_involutive signature (reference + normalized w) (reference_plus_self_ne w hw) reference
  change reflect signature (reference + normalized w) (reflect signature (reference + normalized w) reference) = reference at h
  rw [← reflectionMatrix_mulVec, ← reflectionMatrix_mulVec] at h
  change (reflectionAt w).mulVec ((reflectionAt w).mulVec reference) = reference at h
  rw [reflectionAt_reference w hw, Matrix.mulVec_neg] at h
  simpa only [neg_neg] using congrArg Neg.neg h

/-- Transitivity on positive lines, in normalized affine coordinates. -/
theorem unitary_moves_normalized (x y : ι → ℂ) (hx : radiusSq x < 1) (hy : radiusSq y < 1) :
    ∃ U : Matrix (Index ι) (Index ι) ℂ, star U * signatureMatrix * U = signatureMatrix ∧
      U.mulVec (normalized x) = normalized y := by
  refine ⟨reflectionAt y * reflectionAt x, ?_, ?_⟩
  · rw [star_mul]
    calc
      _ = star (reflectionAt x) * (star (reflectionAt y) * signatureMatrix * reflectionAt y) * reflectionAt x := by
        noncomm_ring
      _ = _ := by rw [reflectionAt_unitary y hy, reflectionAt_unitary x hx]
  · rw [← Matrix.mulVec_mulVec, reflectionAt_reverse x hx, Matrix.mulVec_neg, reflectionAt_reference y hy, neg_neg]

end

end Mumford.BallPeriods
