import MumfordUpstream.IntervalRayCrossingSign
import MumfordUpstream.CyclicPeriodRealBranchRays
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Explicit counterclockwise circle arcs in the actual branch disk. -/

namespace MumfordUpstream

open CategoryTheory Metric Set
open CyclicPeriodCompactCurve

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

private def arcAngle (a b : ℝ) (t : ℝ) : ℝ := a + (b - a) * t

/-- The endpoint convention keeps the angle unwrapped even across the
last ray. -/
def branchCircleArc (r a b : ℝ) : TopCat.I ⟶ TopCat.of ℂ :=
  TopCat.ofHom ⟨fun t => (r : ℂ) * unitDirection (arcAngle a b t.down.val), by
    unfold unitDirection arcAngle
    have ht : Continuous (fun t : TopCat.I.{0} => t.down.val) :=
      continuous_subtype_val.comp continuous_uliftDown
    fun_prop⟩

theorem branchCircleArc_zero (r a b : ℝ) : branchCircleArc r a b 0 = (r : ℂ) * unitDirection a := by
  change (r : ℂ) * unitDirection (arcAngle a b 0) = _
  simp [arcAngle]

theorem branchCircleArc_one (r a b : ℝ) : branchCircleArc r a b 1 = (r : ℂ) * unitDirection b := by
  change (r : ℂ) * unitDirection (arcAngle a b 1) = _
  simp [arcAngle]

theorem norm_branchCircleArc (r a b : ℝ) (t : TopCat.I) : ‖branchCircleArc r a b t‖ = |r| := by
  change ‖(r : ℂ) * unitDirection (arcAngle a b t.down.val)‖ = _
  simp only [unitDirection,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp_ofReal_mul_I,mul_one]

/-- The arc is an actual path on the chosen open uniformizer disk. -/
def branchCircleArcInDisk (R r a b : ℝ) (hr : |r| < R) :
    TopCat.I ⟶ TopCat.of (Metric.ball (0 : ℂ) R) :=
  TopCat.ofHom ⟨fun t => ⟨branchCircleArc r a b t, by
    rw [mem_ball_zero_iff,norm_branchCircleArc]
    exact hr⟩, (branchCircleArc r a b).hom.continuous.subtype_mk _⟩

@[simp] theorem branchCircleArcInDisk_val (R r a b : ℝ) (hr : |r| < R) (t : TopCat.I) :
    (branchCircleArcInDisk R r a b hr t).val = branchCircleArc r a b t := rfl

/-- Every strict intermediate angle is attained through an interior
point of the actual arc. -/
theorem branchCircleArc_at_intermediate_angle (r a b θ : ℝ) (ha : a < θ) (hb : θ < b) :
    ∃ t : TopCat.I, 0 < t.down.val ∧ t.down.val < 1 ∧
      branchCircleArc r a b t = (r : ℂ) * unitDirection θ := by
  let u := (θ - a) / (b - a)
  have hAB : 0 < b - a := sub_pos.mpr (ha.trans hb)
  have h0 : 0 < u := div_pos (sub_pos.mpr ha) hAB
  have h1 : u < 1 := (div_lt_one hAB).mpr (sub_lt_sub_right hb a)
  refine ⟨⟨u,h0.le,h1.le⟩,h0,h1,?_⟩
  change (r : ℂ) * unitDirection (arcAngle a b u) = _
  have he : arcAngle a b u = θ := by
    dsimp only [arcAngle,u]
    field_simp [hAB.ne'] <;> ring
  rw [he]

private theorem arcAngle_mem (a b : ℝ) (hab : a ≤ b) (t : TopCat.I) :
    arcAngle a b t.down.val ∈ Icc a b := by
  have hn : 0 ≤ b - a := sub_nonneg.mpr hab
  have h₀ := mul_nonneg hn t.down.property.1
  have h₁ : (b - a) * t.down.val ≤ b - a := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left t.down.property.2 hn
  exact ⟨by dsimp [arcAngle]; linarith, by dsimp [arcAngle]; linarith⟩

/-- Within one angular turn an actual circle arc meets exactly the ray
directions between its endpoints. -/
theorem branchCircleArc_hits_ray_iff (r a b θ : ℝ) (hr : r ≠ 0) (hab : a ≤ b)
    (hWidth : b - a < 2 * Real.pi) (hθ : θ ∈ Ico a (a + 2 * Real.pi)) :
    (∃ t : TopCat.I, branchCircleArc r a b t = (r : ℂ) * unitDirection θ) ↔ θ ∈ Icc a b := by
  constructor
  · rintro ⟨t,ht⟩
    let ang := arcAngle a b t.down.val
    have hang : ang ∈ Icc a b := arcAngle_mem a b hab t
    have hang' : ang ∈ Ico a (a + 2 * Real.pi) := ⟨hang.1,by linarith [hang.2]⟩
    have hE : Circle.exp ang = Circle.exp θ := by
      apply Subtype.ext
      change unitDirection ang = unitDirection θ
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr) ht
    have he := Circle.exp_injOn_Ico (a := a) (b := a + 2 * Real.pi)
      (by linarith) hang' hθ hE
    exact he ▸ hang
  · intro h
    by_cases h₀ : θ = a
    · subst θ
      exact ⟨0,branchCircleArc_zero _ _ _⟩
    by_cases h₁ : θ = b
    · subst θ
      exact ⟨1,branchCircleArc_one _ _ _⟩
    obtain ⟨t,_,_,ht⟩ := branchCircleArc_at_intermediate_angle r a b θ
      (lt_of_le_of_ne h.1 (Ne.symm h₀)) (lt_of_le_of_ne h.2 h₁)
    exact ⟨t,ht⟩

/-- The arc from a ray to the next ray of the same parity has the
original branch-ray endpoints. -/
theorem branchCircleArc_ray_endpoints (m k : ℕ) (r : ℝ) :
    let a := branchCircleArc r (intervalBranchRayAngle m k) (intervalBranchRayAngle m (k+2))
    a 0 = intervalBranchRay m k r ∧ a 1 = intervalBranchRay m (k+2) r := by
  exact ⟨branchCircleArc_zero _ _ _, branchCircleArc_one _ _ _⟩

#print axioms branchCircleArc_at_intermediate_angle
#print axioms branchCircleArc_hits_ray_iff
#print axioms branchCircleArc_ray_endpoints

end

end MumfordUpstream
