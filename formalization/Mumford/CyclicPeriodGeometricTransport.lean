import Mumford.CyclicPeriodMultivariatePathIntegral

/-! A common compact root sends each lifted interval to an actual
interval in the new cover, preserving the junctions of closed words. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology Set Metric MeasureTheory

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {b : CoverType} {p q : IncidenceIndex → ℂ} {K : Set ℂ} {u : ℂ → ℂ}

private theorem avoid_of_nonzero_covering_coordinate (q : IncidenceIndex → ℂ) (t y : ℂ)
    (hy : y ≠ 0) (hEq : y^b.coverDegree = (coverBranchPolynomial b q).eval t) :
    t ∉ Set.range q := by
  have he : y^b.coverDegree = (coverBranchPolynomial b (fun i => q i+0*0)).eval t := by
    simpa only [zero_mul,add_zero] using hEq
  simpa only [zero_mul,add_zero] using unbranched_at_parameter b q (fun _ => 0) 0 t y hy he

/-- The common root sends a point over the compact set to the actual
unbranched cover of the moved configuration. -/
def transportUnbranchedPoint (x : unbranchedCover b p) (hx : x.val.1 ∈ K)
    (hU : ∀ t ∈ K, u t ≠ 0 ∧ u t ^ b.coverDegree * (coverBranchPolynomial b p).eval t =
      (coverBranchPolynomial b q).eval t) : unbranchedCover b q := by
  have hY : x.val.2 ≠ 0 := by
    intro he
    have h := x.property.2
    rw [he,zero_pow b.coverDegree_ne_zero] at h
    exact unbranched_coverEvaluation_ne_zero b p _ x.property.1 h.symm
  have hh : (u x.val.1*x.val.2)^b.coverDegree = (coverBranchPolynomial b q).eval x.val.1 := by
    rw [mul_pow,x.property.2]
    exact (hU _ hx).2
  exact ⟨(x.val.1,u x.val.1*x.val.2),
    avoid_of_nonzero_covering_coordinate q _ _ (mul_ne_zero (hU _ hx).1 hY) hh,hh⟩

theorem transportUnbranchedPoint_val (x : unbranchedCover b p) (hx : x.val.1 ∈ K)
    (hU : ∀ t ∈ K, u t ≠ 0 ∧ u t ^ b.coverDegree * (coverBranchPolynomial b p).eval t =
      (coverBranchPolynomial b q).eval t) :
    (transportUnbranchedPoint x hx hU).val = (x.val.1,u x.val.1*x.val.2) := rfl

namespace CoverIntervalPath

theorem start_mem_of_mapsTo (P : CoverIntervalPath b p) (hP : MapsTo P.base (uIcc (0:ℝ) 1) K) :
    P.start.val.1 ∈ K :=
  congrArg Prod.fst P.start_eq ▸ hP (left_mem_uIcc : (0:ℝ) ∈ uIcc 0 1)

theorem finish_mem_of_mapsTo (P : CoverIntervalPath b p) (hP : MapsTo P.base (uIcc (0:ℝ) 1) K) :
    P.finish.val.1 ∈ K :=
  congrArg Prod.fst P.finish_eq ▸ hP (right_mem_uIcc : (1:ℝ) ∈ uIcc 0 1)

/-- Transport the actual lifted interval, keeping its base path and
base velocity. The starting and finishing points are transported by
the same map, so adjoining intervals still have the same junction. -/
def transportByRoot (P : CoverIntervalPath b p) (hP : MapsTo P.base (uIcc (0:ℝ) 1) K)
    (hu : ContinuousOn u K)
    (hU : ∀ t ∈ K, u t ≠ 0 ∧ u t ^ b.coverDegree * (coverBranchPolynomial b p).eval t =
      (coverBranchPolynomial b q).eval t) : CoverIntervalPath b q := by
  let Y (t : ℝ) := u (P.base t)*P.lift t
  have hLift (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      (Y t)^b.coverDegree = (coverBranchPolynomial b q).eval (P.base t) := by
    dsimp only [Y]
    rw [mul_pow,P.covering_eq t ht]
    exact (hU _ (hP ht)).2
  have hLift₀ (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : Y t ≠ 0 := by
    apply mul_ne_zero (hU _ (hP ht)).1
    intro he
    have h := P.covering_eq t ht
    rw [he,zero_pow b.coverDegree_ne_zero] at h
    exact unbranched_coverEvaluation_ne_zero b p _ (P.avoids_branches t ht) h.symm
  let changePoint (z : ℂ × ℂ) := (z.1,u z.1*z.2)
  exact { start := transportUnbranchedPoint P.start (P.start_mem_of_mapsTo hP) hU
          finish := transportUnbranchedPoint P.finish (P.finish_mem_of_mapsTo hP) hU
          base := P.base
          lift := Y
          start_eq := congrArg changePoint P.start_eq
          finish_eq := congrArg changePoint P.finish_eq
          continuous_base := P.continuous_base
          continuous_lift := (hu.comp P.continuous_base hP).mul P.continuous_lift
          differentiable_base := P.differentiable_base
          continuous_velocity := P.continuous_velocity
          avoids_branches := fun t ht => avoid_of_nonzero_covering_coordinate q _ _ (hLift₀ t ht) (hLift t ht)
          covering_eq := hLift }

theorem transportByRoot_integral_one (P : CoverIntervalPath b p)
    (hP : MapsTo P.base (uIcc (0:ℝ) 1) K) (hu : ContinuousOn u K)
    (hU : ∀ t ∈ K, u t ≠ 0 ∧ u t ^ b.coverDegree * (coverBranchPolynomial b p).eval t =
      (coverBranchPolynomial b q).eval t) :
    (P.transportByRoot hP hu hU).integral (fun _ => 1) =
      ∫ t in (0:ℝ)..1, deriv P.base t * (u (P.base t)*P.lift t)⁻¹ := by
  simp [transportByRoot,CoverIntervalPath.integral,one_div]

end CoverIntervalPath

#print axioms transportUnbranchedPoint_val
#print axioms CoverIntervalPath.transportByRoot
#print axioms CoverIntervalPath.transportByRoot_integral_one

end

end Mumford.CyclicPeriodField
