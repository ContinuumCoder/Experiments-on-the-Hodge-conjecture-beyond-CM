import MumfordUpstream.CyclicPeriodBranchRadiusCut
import MumfordUpstream.PolarCircleClipping
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! The continuation of a branch ray under a small complex slope
change has the correctly signed angular drift. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Set Polynomial Metric Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option maxHeartbeats 920000

/-- A continuous root which starts at one over the right half-plane
agrees with the root given by the principal logarithm. -/
theorem continuous_branch_root_eq_principal
    {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (m : ℕ) (hm : m ≠ 0) (f v : T → ℂ) (hf : Continuous f) (hv : Continuous v)
    (hRight : ∀ t : T, 0 < (f t).re) (hV : ∀ t : T, v t ^ m = f t)
    (t₀ : T) (hf₀ : f t₀ = 1) (hv₀ : v t₀ = 1) :
    ∀ t : T, v t = Complex.exp (Complex.log (f t)/(m : ℂ)) := by
  let r (t : T) := Complex.exp (Complex.log (f t)/(m : ℂ))
  have hLog : Continuous (fun t => Complex.log (f t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact hf.continuousAt.clog (Complex.mem_slitPlane_iff.mpr (Or.inl (hRight t)))
  have hR : Continuous r := Complex.continuous_exp.comp (hLog.div_const _)
  have hr₀ (t : T) : r t ≠ 0 := Complex.exp_ne_zero _
  have hf_ne (t : T) : f t ≠ 0 := by
    intro he
    have h := hRight t
    rw [he,Complex.zero_re] at h
    exact (lt_irrefl _) h
  have hPow (t : T) : (r t)^m = f t := by
    have hCast : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hMul : (m : ℂ)*(Complex.log (f t)/(m : ℂ)) = Complex.log (f t) := by field_simp
    dsimp only [r]
    rw [← Complex.exp_nat_mul,hMul,Complex.exp_log (hf_ne t)]
  have hrOne : r t₀ = 1 := by simp [r,hf₀]
  let q (t : T) := v t / r t
  have hQ : Continuous q := hv.div hR hr₀
  have hQpow (t : T) : q t ^ m = 1 := by
    change (v t / r t)^m = 1
    rw [div_pow,hV,hPow,div_self (hf_ne t)]
  have hFinite : (range q).Finite := by
    apply (finite_setOfPred_isRoot (monic_X_pow_sub_C (1:ℂ) hm).ne_zero).subset
    rintro _ ⟨t,rfl⟩
    simpa only [Set.mem_setOf_eq,IsRoot,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] using hQpow t
  have hQone : q t₀ = 1 := by simp [q,hv₀,hrOne]
  intro t
  have ht : q t = q t₀ := by
    by_contra hne
    exact hFinite.not_infinite ((isPreconnected_range hQ).infinite_of_nontrivial
      ⟨q t,mem_range_self t,q t₀,mem_range_self t₀,hne⟩)
  have he := (div_eq_iff (hr₀ t)).mp (ht.trans hQone)
  simpa [r] using he

/-- Its unit direction is the principal argument divided by the
ramification order. In particular the motion has the sign of the
imaginary part of the perturbed slope. -/
theorem principal_branch_root_unit_direction (m : ℕ) (f : ℂ) :
    let r := Complex.exp (Complex.log f/(m : ℂ))
    r/(‖r‖ : ℂ) = unitDirection (f.arg/(m : ℝ)) := by
  intro r
  let L := Complex.log f/(m : ℂ)
  have hIm : L.im = f.arg/(m : ℝ) := by
    change (Complex.log f / ((m : ℝ) : ℂ)).im = _
    rw [div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,zero_add,Complex.log_im,div_eq_mul_inv]
  have hr : r = (Real.exp L.re : ℂ)*unitDirection L.im := by
    change Complex.exp L = _
    rw [unitDirection,Complex.ofReal_exp,← Complex.exp_add,Complex.re_add_im]
  have hNorm : ‖r‖ = Real.exp L.re := Complex.norm_exp _
  have hn : (Real.exp L.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  rw [hNorm,hr,hIm]
  field_simp

theorem principal_branch_root_angle_pos (m : ℕ) (hm : m ≠ 0) (f : ℂ) (hf : 0 < f.im) :
    0 < f.arg/(m : ℝ) := by
  have hArg : 0 < f.arg := by
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hf.le) ?_
    intro h
    exact hf.ne' ((Complex.arg_eq_zero_iff.mp h.symm).2)
  exact div_pos hArg (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))

theorem principal_branch_root_angle_neg (m : ℕ) (hm : m ≠ 0) (f : ℂ) (hf : f.im < 0) :
    f.arg/(m : ℝ) < 0 :=
  div_neg_of_neg_of_pos (Complex.arg_neg_iff.mpr hf) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))

theorem principal_branch_root_abs_angle_lt (m : ℕ) (hm : m ≠ 0) (f : ℂ) (hf : 0 < f.re) :
    |f.arg/(m : ℝ)| < Real.pi/(m : ℝ) := by
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hArg : f.arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi f)
    (Complex.slitPlane_arg_ne_pi (Complex.mem_slitPlane_iff.mpr (Or.inl hf)))
  rw [abs_div,abs_of_pos hm₀]
  exact div_lt_div_of_pos_right (abs_lt.mpr ⟨Complex.neg_pi_lt_arg f,hArg⟩) hm₀

/-- In an actual native branch chart, the unit direction of a
continuously moved point rotates by the principal argument of the
base displacement ratio divided by the ramification index. -/
theorem compactPeriod_branchChart_direction_relative
    {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (i : IncidenceIndex) {r : ℝ}
    (u : C(ball (0 : ℂ) r, schemeComplexPoints (compactPeriodOver b p hp)))
    (hU : ∀ z : ball (0 : ℂ) r, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u z) =
      finiteParameterPoint (branchParameter b p i z.val))
    (v : T → ball (0 : ℂ) r) (hv : Continuous v)
    (f : T → ℂ) (hf : Continuous f) (t₀ : T) (h₀ : f t₀ ≠ 0)
    (hRight : ∀ t : T, 0 < (f t/f t₀).re)
    (hProj : ∀ t : T, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u (v t)) =
      finiteParameterPoint (p i+f t)) :
    ∀ t : T, (v t).val/(‖(v t).val‖ : ℂ) =
      ((v t₀).val/(‖(v t₀).val‖ : ℂ)) *
        unitDirection ((f t/f t₀).arg/(ramificationIndex b i : ℝ)) := by
  let m := ramificationIndex b i
  let w := fun t : T => (v t).val
  have hm : m ≠ 0 := by have := ramificationIndex_ge_two b i; omega
  have hw : Continuous w := continuous_subtype_val.comp hv
  have hPow (t : T) : w t ^ m = f t := by
    have h := finiteParameterPoint_injective ((hU (v t)).symm.trans (hProj t))
    exact add_left_cancel h
  have hw₀ : w t₀ ≠ 0 := by
    intro h
    exact h₀ ((hPow t₀).symm.trans (by rw [h,zero_pow hm]))
  let F (t : T) := f t/f t₀
  let W (t : T) := w t/w t₀
  have hFollow := continuous_branch_root_eq_principal m hm F W
    (hf.div_const _) (hw.div_const _) hRight (fun t => by
      dsimp only [F,W]
      rw [div_pow,hPow,hPow]) t₀ (div_self h₀) (div_self hw₀)
  intro t
  let s := Complex.exp (Complex.log (F t)/(m : ℂ))
  have hs : w t = w t₀*s := by
    have h : w t/w t₀ = s := hFollow t
    exact ((div_eq_iff hw₀).mp h).trans (mul_comm _ _)
  have hUnit := principal_branch_root_unit_direction m (F t)
  change w t/(‖w t‖ : ℂ) = (w t₀/(‖w t₀‖ : ℂ))*unitDirection ((F t).arg/(m : ℝ))
  rw [← hUnit,hs,norm_mul,Complex.ofReal_mul,mul_div_mul_comm]

#print axioms continuous_branch_root_eq_principal
#print axioms principal_branch_root_unit_direction
#print axioms principal_branch_root_angle_pos
#print axioms principal_branch_root_angle_neg
#print axioms principal_branch_root_abs_angle_lt
#print axioms compactPeriod_branchChart_direction_relative

end

end MumfordUpstream.CyclicPeriodCompactCurve
