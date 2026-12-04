import Mumford.CyclicPeriodAnalyticPotential
import Mathlib.Topology.Connected.TotallyDisconnected

/-! In a single analytic covering chart, replacing a path by another
path with the same endpoints leaves the actual holomorphic period unchanged. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Set Metric MeasureTheory

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {b : CoverType} {p : IncidenceIndex → ℂ}

/-- The actual interval integral is a difference of primitive values
on one analytic disk. -/
theorem coverInterval_integral_eq_diskPrimitive (D : UnbranchedAnalyticDisk b p)
    (P : CoverIntervalPath b p) (q G : ℂ → ℂ)
    (hQ : ContinuousOn q (Metric.ball D.center D.radius))
    (hG : ∀ z ∈ Metric.ball D.center D.radius, HasDerivAt G (q z/D.root z) z)
    (hBase : MapsTo P.base (uIcc (0:ℝ) 1) (Metric.ball D.center D.radius))
    (hLift : EqOn P.lift (D.root ∘ P.base) (uIcc (0:ℝ) 1)) :
    P.integral q = G (P.base 1)-G (P.base 0) := by
  let c (z : ℂ) := q z/D.root z
  let f' (t : ℝ) := deriv P.base t * c (P.base t)
  have hT : ContinuousOn (G ∘ P.base) (Icc (0:ℝ) 1) := by
    rw [← uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)]
    exact (show ContinuousOn G (Metric.ball D.center D.radius) from fun z hz =>
      (hG z hz).continuousAt.continuousWithinAt).comp P.continuous_base hBase
  have hC : ContinuousOn c (Metric.ball D.center D.radius) := hQ.div
    (fun z hz => (D.root_analytic z hz).continuousAt.continuousWithinAt) (fun z hz => D.root_ne_zero hz)
  have hInt : IntervalIntegrable f' volume 0 1 :=
    (P.continuous_velocity.mul (hC.comp P.continuous_base hBase)).intervalIntegrable
  have hDeriv (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt (G ∘ P.base) (f' t) t := by
    have hti : t ∈ uIcc (0:ℝ) 1 := by
      rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)]
      exact Ioo_subset_Icc_self ht
    have hI : uIcc (0:ℝ) 1 ∈ nhds t := by
      rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)]
      exact Icc_mem_nhds ht.1 ht.2
    have hD := ((P.differentiable_base t hti).differentiableAt hI).hasDerivAt
    have h := ((hG _ (hBase hti)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hD
    change HasDerivAt (G ∘ P.base) (f' t) t at h
    exact h
  have hEq : P.integral q = ∫ t in (0:ℝ)..1, f' t := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact congrArg (fun y => deriv P.base t*(q (P.base t)/y)) (hLift ht)
  rw [hEq]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hT hDeriv hInt

/-- Local primitives give independence of the actual integral under
replacement of a lifted path within the chosen analytic disk. -/
theorem coverInterval_integral_eq_of_common_disk (D : UnbranchedAnalyticDisk b p)
    (q : ℂ → ℂ) (hq : DifferentiableOn ℂ q (Metric.ball D.center D.radius))
    (P Q : CoverIntervalPath b p)
    (hP : MapsTo P.base (uIcc (0:ℝ) 1) (Metric.ball D.center D.radius))
    (hQ : MapsTo Q.base (uIcc (0:ℝ) 1) (Metric.ball D.center D.radius))
    (hPLift : EqOn P.lift (D.root ∘ P.base) (uIcc (0:ℝ) 1))
    (hQLift : EqOn Q.lift (D.root ∘ Q.base) (uIcc (0:ℝ) 1))
    (hs : P.start = Q.start) (hf : P.finish = Q.finish) : P.integral q = Q.integral q := by
  have hRoot : DifferentiableOn ℂ D.root (Metric.ball D.center D.radius) :=
    fun z hz => (D.root_analytic z hz).differentiableAt.differentiableWithinAt
  obtain ⟨G,hG⟩ := (hq.div hRoot (fun z hz => D.root_ne_zero hz)).isExactOn_ball
  have h0 : P.base 0 = Q.base 0 := congrArg Prod.fst
    (P.start_eq.trans ((congrArg Subtype.val hs).trans Q.start_eq.symm))
  have h1 : P.base 1 = Q.base 1 := congrArg Prod.fst
    (P.finish_eq.trans ((congrArg Subtype.val hf).trans Q.finish_eq.symm))
  rw [coverInterval_integral_eq_diskPrimitive D P q G hq.continuousOn hG hP hPLift,
    coverInterval_integral_eq_diskPrimitive D Q q G hq.continuousOn hG hQ hQLift,h0,h1]

/-- A continuous lift over one disk stays on the initial sheet. This uses
the actual cyclic equation and the discreteness of the roots of unity. -/
theorem coverInterval_lift_eq_diskRoot (D : UnbranchedAnalyticDisk b p) (P : CoverIntervalPath b p)
    (hBase : MapsTo P.base (uIcc (0:ℝ) 1) (Metric.ball D.center D.radius))
    (hStart : P.lift 0 = D.root (P.base 0)) :
    EqOn P.lift (D.root ∘ P.base) (uIcc (0:ℝ) 1) := by
  let I := uIcc (0:ℝ) 1
  let a (t : ℝ) := P.lift t / D.root (P.base t)
  have hRoot : ContinuousOn D.root (Metric.ball D.center D.radius) :=
    fun z hz => (D.root_analytic z hz).continuousAt.continuousWithinAt
  have ha : ContinuousOn a I :=
    P.continuous_lift.div (hRoot.comp P.continuous_base hBase) (fun t ht => D.root_ne_zero (hBase ht))
  have hEq (t : ℝ) (ht : t ∈ I) : a t ^ b.coverDegree = 1 := by
    have hN := pow_ne_zero b.coverDegree (D.root_ne_zero (hBase ht))
    change (P.lift t/D.root (P.base t))^b.coverDegree = 1
    rw [div_pow,P.covering_eq t ht,← D.covering_eq _ (hBase ht),div_self hN]
  have hRoots : Set.Finite {z : ℂ | z ^ b.coverDegree = 1} := by
    have hN : (X^b.coverDegree-C (1:ℂ) : ℂ[X]) ≠ 0 :=
      (monic_X_pow_sub_C _ b.coverDegree_ne_zero).ne_zero
    have he : {z : ℂ | z ^ b.coverDegree = 1} =
        {z : ℂ | IsRoot (X^b.coverDegree-C (1:ℂ) : ℂ[X]) z} := by
      ext z
      simp [Polynomial.IsRoot,eval_sub,eval_pow,eval_X,sub_eq_zero]
    rw [he]
    exact finite_setOfPred_isRoot hN
  have hFin : Set.Finite (a '' I) := hRoots.subset (by rintro _ ⟨s,hs,rfl⟩; exact hEq s hs)
  have hCon : IsPreconnected I := by
    dsimp only [I]
    rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)]
    exact isPreconnected_Icc
  have hSub : (a '' I).Subsingleton := ((hCon.image a ha).isDiscrete_iff_subsingleton).mp hFin.isDiscrete
  have h0 : (0:ℝ) ∈ I := left_mem_uIcc
  have ha0 : a 0 = 1 := by change P.lift 0 / D.root (P.base 0) = 1; rw [hStart,div_self (D.root_ne_zero (hBase h0))]
  intro t ht
  have he : a t = a 0 := hSub ⟨t,ht,rfl⟩ ⟨0,h0,rfl⟩
  rw [ha0] at he
  have hh := (div_eq_iff (D.root_ne_zero (hBase ht))).mp he
  simpa only [one_mul,Function.comp_apply] using hh

/-- The initial sheet suffices for replacement by a path in the same
base disk. Continuity keeps both lifts on that sheet. -/
theorem coverInterval_integral_eq_of_common_disk_from_initial_sheet (D : UnbranchedAnalyticDisk b p)
    (q : ℂ → ℂ) (hq : DifferentiableOn ℂ q (Metric.ball D.center D.radius))
    (P Q : CoverIntervalPath b p)
    (hP : MapsTo P.base (uIcc (0:ℝ) 1) (Metric.ball D.center D.radius))
    (hQ : MapsTo Q.base (uIcc (0:ℝ) 1) (Metric.ball D.center D.radius))
    (hStart : P.lift 0 = D.root (P.base 0))
    (hs : P.start = Q.start) (hf : P.finish = Q.finish) : P.integral q = Q.integral q := by
  have hPair : (P.base 0,P.lift 0) = (Q.base 0,Q.lift 0) :=
    P.start_eq.trans ((congrArg Subtype.val hs).trans Q.start_eq.symm)
  have hBase₀ : P.base 0 = Q.base 0 := congrArg Prod.fst hPair
  have hLift₀ : P.lift 0 = Q.lift 0 := congrArg Prod.snd hPair
  have hStartQ : Q.lift 0 = D.root (Q.base 0) := by
    rw [← hBase₀,← hLift₀]
    exact hStart
  exact coverInterval_integral_eq_of_common_disk D q hq P Q hP hQ
    (coverInterval_lift_eq_diskRoot D P hP hStart) (coverInterval_lift_eq_diskRoot D Q hQ hStartQ) hs hf

#print axioms coverInterval_integral_eq_of_common_disk
#print axioms coverInterval_lift_eq_diskRoot
#print axioms coverInterval_integral_eq_of_common_disk_from_initial_sheet

end

end Mumford.CyclicPeriodField
