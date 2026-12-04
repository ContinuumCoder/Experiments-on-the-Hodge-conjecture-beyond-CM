import Mumford.CyclicPeriodPathPotential
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Reversing the parameter of a genuine lifted path reverses its
period, so the sign operation on closed path chains is geometric. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Set MeasureTheory

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CoverIntervalPath

variable {b : CoverType} {p : IncidenceIndex → ℂ}

private theorem one_sub_maps_interval :
    Set.MapsTo (fun s : ℝ => 1-s) (uIcc (0:ℝ) 1) (uIcc (0:ℝ) 1) := by
  intro s hs
  rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] at hs ⊢
  exact ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩

/-- Reverse the parametrization of the actual covering path. -/
def reverse (P : CoverIntervalPath b p) : CoverIntervalPath b p := by
  let R (s : ℝ) := 1-s
  have hR : Continuous R := continuous_const.sub continuous_id
  have hdR : Differentiable ℝ R := (differentiable_const (c := (1:ℝ))).sub differentiable_id
  refine { start := P.finish
           finish := P.start
           base := P.base ∘ R
           lift := P.lift ∘ R
           start_eq := by simpa [R] using P.finish_eq
           finish_eq := by simpa [R] using P.start_eq
           continuous_base := P.continuous_base.comp hR.continuousOn one_sub_maps_interval
           continuous_lift := P.continuous_lift.comp hR.continuousOn one_sub_maps_interval
           differentiable_base := P.differentiable_base.comp hdR.differentiableOn one_sub_maps_interval
           continuous_velocity := ?_
           avoids_branches := fun s hs => P.avoids_branches (R s) (one_sub_maps_interval hs)
           covering_eq := fun s hs => P.covering_eq (R s) (one_sub_maps_interval hs) }
  have he : deriv (P.base ∘ R) = (fun s => -(deriv P.base (R s))) := by
    funext s
    exact deriv_comp_const_sub P.base 1 s
  rw [he]
  exact (P.continuous_velocity.comp hR.continuousOn one_sub_maps_interval).neg

theorem integral_reverse (P : CoverIntervalPath b p) (q : ℂ → ℂ) :
    P.reverse.integral q = -P.integral q := by
  change (∫ t in (0:ℝ)..1, deriv (fun s : ℝ => P.base (1-s)) t *
      (q (P.base (1-t))/P.lift (1-t))) = _
  simp only [deriv_comp_const_sub,neg_mul]
  rw [intervalIntegral.integral_neg]
  have h := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => deriv P.base t * (q (P.base t)/P.lift t)) (a := 0) (b := 1) 1
  norm_num at h
  rw [h]
  rfl

end CoverIntervalPath

/-- Chains built from genuine parametrized paths without a separate
formal sign operation. -/
inductive GeometricCoverPeriodChain {b : CoverType} {p : IncidenceIndex → ℂ} (q : ℂ → ℂ) :
    unbranchedCover b p → unbranchedCover b p → ℂ → Prop
  | refl (x) : GeometricCoverPeriodChain q x x 0
  | path (P : CoverIntervalPath b p) : GeometricCoverPeriodChain q P.start P.finish (P.integral q)
  | trans {x y z a b} : GeometricCoverPeriodChain q x y a → GeometricCoverPeriodChain q y z b →
      GeometricCoverPeriodChain q x z (a+b)

theorem GeometricCoverPeriodChain.reverse {b : CoverType} {p : IncidenceIndex → ℂ} {q : ℂ → ℂ}
    {x y : unbranchedCover b p} {z : ℂ} (h : GeometricCoverPeriodChain q x y z) :
    GeometricCoverPeriodChain q y x (-z) := by
  induction h with
  | refl x => simpa using (GeometricCoverPeriodChain.refl (q := q) x)
  | path P =>
    have he := GeometricCoverPeriodChain.path (q := q) P.reverse
    rw [CoverIntervalPath.integral_reverse] at he
    exact he
  | trans h₁ h₂ ih₁ ih₂ => simpa [neg_add,add_comm] using ih₂.trans ih₁

theorem coverPeriodChain_iff_geometric {b : CoverType} {p : IncidenceIndex → ℂ} (q : ℂ → ℂ)
    (x y : unbranchedCover b p) (z : ℂ) : CoverPeriodChain q x y z ↔ GeometricCoverPeriodChain q x y z := by
  constructor
  · intro h
    induction h with
    | refl x => exact .refl x
    | path P => exact .path P
    | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂
    | reverse h ih => exact ih.reverse
  · intro h
    induction h with
    | refl x => exact .refl x
    | path P => exact .path P
    | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

#print axioms CoverIntervalPath.integral_reverse
#print axioms coverPeriodChain_iff_geometric

end

end Mumford.CyclicPeriodField
