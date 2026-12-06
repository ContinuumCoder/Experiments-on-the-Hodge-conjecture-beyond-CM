import MumfordUpstream.CyclicPeriodDisplacedBranchMotion
import MumfordUpstream.PeriodDisplacedCycle

/-! Exact circle cuts of the initial ray of a displaced horizontal
path, retaining its original full-interval parameter. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Metric Set Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev X := schemePointSpace (compactPeriodOver b p hp)

theorem periodSquareSlice_cut_of_ray
    (F : C(closedIntervalSquare,X b p hp)) (v : unitInterval)
    (m : ℕ) (hm : m ≠ 0) {r : ℝ} (hr : 0 < r) (u : C(ball (0 : ℂ) r,X b p hp))
    (hu₀ : periodSquareSlice F v 0 = u ⟨0,mem_ball_self hr⟩)
    (d : ℝ) (hd : 0 < d) (hd₁ : d ≤ 1) (q : ℂ) (hq : q ≠ 0)
    (hRay : ∀ t (ht : t ∈ Ioo (0 : ℝ) d), ∃ z : ball (0 : ℂ) r,
      z.val = (t^((m : ℝ)⁻¹) : ℝ)*q ∧
        liftedSquareFirstHalfEdge b p hp F v (ULift.up ⟨t,⟨ht.1.le,ht.2.le.trans hd₁⟩⟩) = u z)
    (ρ : ℝ) (hρ : 0 < ρ) (hρd : ρ < d^((m : ℝ)⁻¹) * ‖q‖) :
    ∃ (t : TopCat.I) (z : ball (0 : ℂ) r),
      0 < t.down.val ∧ t.down.val < 1/2 ∧
      z.val = (ρ : ℂ)*(q/(‖q‖ : ℂ)) ∧ ‖z.val‖ = ρ ∧
      periodSquareSlice F v t = u z ∧
      ∀ w : TopCat.I, w.down.val ≤ t.down.val → periodSquareSlice F v w ∈ range u := by
  let τ := (ρ / ‖q‖)^m
  have hqN : 0 < ‖q‖ := norm_pos_iff.mpr hq
  obtain ⟨hTime,hValue⟩ := branchCutTime_spec hm hd hqN hρ hρd
  change τ ∈ Ioo 0 d at hTime
  change τ^((m : ℝ)⁻¹) * ‖q‖ = ρ at hValue
  let t : TopCat.I := ULift.up ⟨τ/2,⟨(half_pos hTime.1).le,by linarith [hTime.2,hd₁]⟩⟩
  obtain ⟨z,hZ,hSlice⟩ := hRay τ hTime
  have hDir : z.val = (ρ : ℂ)*(q/(‖q‖ : ℂ)) := by
    have h : τ^((m : ℝ)⁻¹) = ρ/‖q‖ := (eq_div_iff hqN.ne').mpr hValue
    rw [hZ,h,Complex.ofReal_div]
    ring
  have hRad : ‖z.val‖ = ρ := by
    rw [hDir,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hqN,div_self hqN.ne',mul_one]
  refine ⟨t,z,half_pos hTime.1,by change τ/2 < 1/2; linarith [hTime.2,hd₁],
    hDir,hRad,hSlice,?_⟩
  intro w hw
  by_cases hW : w.down.val = 0
  · have he : w = 0 := ULift.ext _ _ (Subtype.ext hW)
    rw [he,hu₀]
    exact mem_range_self _
  · have hPos : 0 < w.down.val := lt_of_le_of_ne w.down.property.1 (Ne.symm hW)
    have hWt : 2*w.down.val ∈ Ioo (0 : ℝ) d := by
      change w.down.val ≤ τ/2 at hw
      constructor <;> linarith only [hPos,hw,hTime.2]
    obtain ⟨w₀,_,hw₀⟩ := hRay _ hWt
    refine ⟨w₀,?_⟩
    have hEq : periodSquareSlice F v w =
        liftedSquareFirstHalfEdge b p hp F v (ULift.up ⟨2*w.down.val,⟨hWt.1.le,hWt.2.le.trans hd₁⟩⟩) := by
      apply congrArg F
      apply Subtype.ext
      change (w.down.val,v.val) = ((2*w.down.val)/2,v.val)
      exact Prod.ext (by ring) rfl
    exact hw₀.symm.trans hEq.symm

#print axioms periodSquareSlice_cut_of_ray

end

end MumfordUpstream.CyclicPeriodCompactCurve
