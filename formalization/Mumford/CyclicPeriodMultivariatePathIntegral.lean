import Mumford.CyclicPeriodMultivariateDerivative
import Mumford.CyclicPeriodPathPotential
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Strict Fréchet differentiation of the actual transported periods,
using the same compact root transport for all directions and paths. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology Set Metric MeasureTheory

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {E : Type*} [NormedAddCommGroup E]

private theorem continuousOn_compactIntervalIntegral {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (B : Set E) (G : E × ℝ → V)
    (hG : ContinuousOn G (B ×ˢ uIcc (0:ℝ) 1)) :
    ContinuousOn (fun x => ∫ t in (0:ℝ)..1, G (x,t)) B := by
  let clamp (t : ℝ) := max 0 (min t 1)
  have hClamp : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have hMem (t : ℝ) : clamp t ∈ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)]
    exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩
  have hId (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : clamp t = t := by
    rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] at ht
    exact (congrArg (max 0) (min_eq_left ht.2)).trans (max_eq_right ht.1)
  let g (x : B) (t : ℝ) := G (x,clamp t)
  have hg : Continuous (Function.uncurry g) := continuousOn_univ.mp <|
    hG.comp (((continuous_subtype_val.comp continuous_fst).prodMk
      (hClamp.comp continuous_snd)).continuousOn) (fun q _ => ⟨q.1.property,hMem q.2⟩)
  have hgInt : Continuous (fun x : B => ∫ t in (0:ℝ)..1, g x t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 1
  rw [continuousOn_iff_continuous_domRestrict]
  convert hgInt using 1
  funext x
  exact intervalIntegral.integral_congr (fun t ht => by simp only [g,hId t ht])

private theorem intervalIntegrable_of_continuousOn_slice {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (B : Set E) (G : E × ℝ → V)
    (hG : ContinuousOn G (B ×ˢ uIcc (0:ℝ) 1)) (y : E) (hy : y ∈ B) :
    IntervalIntegrable (fun t => G (y,t)) volume 0 1 :=
  (hG.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ ht => ⟨hy,ht⟩)).intervalIntegrable

variable [NormedSpace ℂ E] [ProperSpace E]

private theorem hasStrictFDerivAt_compactPathIntegral {δ : ℝ}
    (F : E × ℝ → ℂ) (F' : E × ℝ → E →L[ℂ] ℂ)
    (hF : ContinuousOn F (Metric.ball (0:E) δ ×ˢ uIcc (0:ℝ) 1))
    (hF' : ContinuousOn F' (Metric.ball (0:E) δ ×ˢ uIcc (0:ℝ) 1))
    (hDeriv : ∀ x ∈ Metric.ball (0:E) δ, ∀ t ∈ uIcc (0:ℝ) 1,
      HasFDerivAt (fun e => F (e,t)) (F' (x,t)) x) (x : E)
    (hx : x ∈ Metric.ball (0:E) δ) :
    HasStrictFDerivAt (fun e => ∫ t in (0:ℝ)..1, F (e,t))
      (∫ t in (0:ℝ)..1, F' (x,t)) x := by
  let I := uIcc (0:ℝ) 1
  let B := Metric.ball (0:E) δ
  apply hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (f' := fun y => ∫ t in (0:ℝ)..1, F' (y,t))
  · filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    obtain ⟨η,hη,hηB⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y hy
    let C := Metric.closedBall y (η/2)
    have hHalf : 0 < η/2 := half_pos hη
    have hCB : C ⊆ B := fun z hz => hηB (Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hz).trans_lt (by linarith)))
    have hCompact : IsCompact ((fun q : E × ℝ => ‖F' q‖) '' (C ×ˢ I)) :=
      ((isCompact_closedBall _ _).prod isCompact_uIcc).image_of_continuousOn
        ((hF'.mono (Set.prod_mono hCB Subset.rfl)).norm)
    obtain ⟨M,hM⟩ := hCompact.bddAbove
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := fun z t => F' (z,t)) (bound := fun _ => M)
      (Metric.ball_mem_nhds y hHalf) ?_ (intervalIntegrable_of_continuousOn_slice B F hF y hy) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      exact (intervalIntegrable_iff.mp (intervalIntegrable_of_continuousOn_slice B F hF z hz)).aestronglyMeasurable
    · exact (intervalIntegrable_iff.mp (intervalIntegrable_of_continuousOn_slice B F' hF' y hy)).aestronglyMeasurable
    · filter_upwards with t ht z hz
      exact hM ⟨(z,t),⟨Metric.ball_subset_closedBall hz,uIoc_subset_uIcc ht⟩,rfl⟩
    · filter_upwards with t ht z hz
      exact hDeriv z (hCB (Metric.ball_subset_closedBall hz)) t (uIoc_subset_uIcc ht)
  · exact (continuousOn_compactIntervalIntegral B F' hF').continuousAt (Metric.isOpen_ball.mem_nhds hx)

variable {b : CoverType} {p : IncidenceIndex → ℂ}

/-- The genuine integral of the reciprocal moving covering coordinate
on the path obtained by keeping the base coordinate fixed. -/
def CoverIntervalPath.transportedPeriod (P : CoverIntervalPath b p) (u : E × ℂ → ℂ)
    (x : E) : ℂ :=
  ∫ t in (0:ℝ)..1, deriv P.base t * (u (x,P.base t)*P.lift t)⁻¹

/-- The strict Fréchet derivative of a transported path period. The same
root can be used for all paths whose projected image is in `K`. -/
theorem CoverIntervalPath.hasStrictFDerivAt_transportedPeriod
    (P : CoverIntervalPath b p) (L : E →L[ℂ] (IncidenceIndex → ℂ))
    (K : Set ℂ) (hPath : Set.MapsTo P.base (uIcc (0:ℝ) 1) K)
    (δ : ℝ) (_hδ : 0 < δ) (u : E × ℂ → ℂ)
    (hU : ContinuousOn u (Metric.ball (0:E) δ ×ˢ K))
    (hRoot : ∀ x ∈ Metric.ball (0:E) δ, ∀ t ∈ K, u (x,t) ≠ 0 ∧
      u (x,t)^b.coverDegree * (coverBranchPolynomial b p).eval t =
        (coverBranchPolynomial b (affineBranchConfiguration p L x)).eval t)
    (hAnalytic : ∀ x ∈ Metric.ball (0:E) δ, ∀ t ∈ K,
      AnalyticAt ℂ (fun z => u (z,t)) x) :
    ∀ x ∈ Metric.ball (0:E) δ, HasStrictFDerivAt (P.transportedPeriod u)
      (∫ t in (0:ℝ)..1, deriv P.base t • reciprocalBranchDifferential b
        (affineBranchConfiguration p L x) L (P.base t) (u (x,P.base t)*P.lift t)) x := by
  let B := Metric.ball (0:E) δ
  let I := uIcc (0:ℝ) 1
  let S := B ×ˢ I
  let T (q : E × ℝ) := P.base q.2
  let Z (q : E × ℝ) := u (q.1,T q)*P.lift q.2
  let Y (q : E × ℝ) := deriv P.base q.2
  let F (q : E × ℝ) := Y q * (Z q)⁻¹
  let F' (q : E × ℝ) := Y q • reciprocalBranchDifferential b
    (affineBranchConfiguration p L q.1) L (T q) (Z q)
  have hLift (x : E) (hx : x ∈ B) (t : ℝ) (ht : t ∈ I) :
      (Z (x,t))^b.coverDegree =
        (coverBranchPolynomial b (affineBranchConfiguration p L x)).eval (P.base t) := by
    dsimp only [Z,T]
    rw [mul_pow,P.covering_eq t ht]
    exact (hRoot x hx _ (hPath ht)).2
  have hLift₀ (x : E) (hx : x ∈ B) (t : ℝ) (ht : t ∈ I) : Z (x,t) ≠ 0 := by
    apply mul_ne_zero (hRoot x hx _ (hPath ht)).1
    intro he
    have h := P.covering_eq t ht
    rw [he,zero_pow b.coverDegree_ne_zero] at h
    exact unbranched_coverEvaluation_ne_zero b p _ (P.avoids_branches t ht) h.symm
  have hAvoid (q : E × ℝ) (hq : q ∈ S) : T q ∉ Set.range (affineBranchConfiguration p L q.1) := by
    have hEq : (Z q)^b.coverDegree = (coverBranchPolynomial b
        (fun i => affineBranchConfiguration p L q.1 i+0*0)).eval (T q) := by
      simpa only [zero_mul,add_zero] using hLift q.1 hq.1 q.2 hq.2
    simpa only [zero_mul,add_zero] using unbranched_at_parameter b
      (affineBranchConfiguration p L q.1) (fun _ => 0) 0 (T q) (Z q) (hLift₀ q.1 hq.1 q.2 hq.2) hEq
  have hT : ContinuousOn T S := P.continuous_base.comp continuous_snd.continuousOn (fun q hq => hq.2)
  have hZ : ContinuousOn Z S := by
    have hu' : ContinuousOn (fun q : E × ℝ => u (q.1,T q)) S :=
      hU.comp (continuous_fst.continuousOn.prodMk hT) (fun q hq => ⟨hq.1,hPath hq.2⟩)
    exact hu'.mul (P.continuous_lift.comp continuous_snd.continuousOn (fun q hq => hq.2))
  have hZ₀ (q : E × ℝ) (hq : q ∈ S) : Z q ≠ 0 := hLift₀ q.1 hq.1 q.2 hq.2
  have hY : ContinuousOn Y S :=
    P.continuous_velocity.comp continuous_snd.continuousOn (fun q hq => hq.2)
  have hF : ContinuousOn F S := hY.mul (hZ.inv₀ hZ₀)
  have hF' : ContinuousOn F' S := by
    apply hY.smul
    unfold reciprocalBranchDifferential
    apply (hZ.inv₀ hZ₀).smul
    apply continuousOn_finsetSum Finset.univ
    intro i _
    have hi : Continuous (fun q : E × ℝ => affineBranchConfiguration p L q.1 i) :=
      (continuous_iff_continuousAt.mpr (fun z => (affineBranchConfiguration_analytic p L z i).continuousAt)).comp continuous_fst
    have hCoeff : ContinuousOn (fun q : E × ℝ => periodWeight b i /
        (T q-affineBranchConfiguration p L q.1 i)) S :=
      continuousOn_const.div (hT.sub hi.continuousOn) (fun q hq =>
        sub_ne_zero.mpr (fun h => hAvoid q hq ⟨i,h.symm⟩))
    have hConst : ContinuousOn (fun _ : E × ℝ => (ContinuousLinearMap.proj i).comp L) S :=
      continuousOn_const
    exact hCoeff.smul hConst
  have hD (x : E) (hx : x ∈ B) (t : ℝ) (ht : t ∈ I) :
      HasFDerivAt (fun z => F (z,t)) (F' (x,t)) x := by
    have hz : AnalyticAt ℂ (fun z => Z (z,t)) x :=
      (hAnalytic x hx _ (hPath ht)).mul (analyticAt_const : AnalyticAt ℂ (fun _ : E => P.lift t) x)
    have hEq : (fun z => (Z (z,t))^b.coverDegree) =ᶠ[𝓝 x]
        (fun z => (coverBranchPolynomial b (affineBranchConfiguration p L z)).eval (T (x,t))) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
      exact hLift z hz t ht
    have hd := hasFDerivAt_reciprocalCoveringCoordinate b p L x (T (x,t))
      (fun z => Z (z,t)) hz (hLift₀ x hx t ht) hEq
    exact hd.const_smul (Y (x,t))
  intro x hx
  exact hasStrictFDerivAt_compactPathIntegral F F' hF hF' hD x hx

#print axioms CoverIntervalPath.hasStrictFDerivAt_transportedPeriod

omit [ProperSpace E] in
/-- The central derivative is the genuine path integral of the weighted
branch variation used in the manuscript. -/
theorem CoverIntervalPath.transportedPeriodDerivative_zero_apply
    (P : CoverIntervalPath b p) (L : E →L[ℂ] (IncidenceIndex → ℂ)) (u : E × ℂ → ℂ)
    (hOne : ∀ t ∈ uIcc (0:ℝ) 1, u (0,P.base t) = 1) (v : E) :
    (∫ t in (0:ℝ)..1, deriv P.base t • reciprocalBranchDifferential b
      (affineBranchConfiguration p L 0) L (P.base t) (u (0,P.base t)*P.lift t)) v =
      P.integral (fun t => (periodVelocityPolynomial b p (L v)).eval t /
        (markedDivisorPolynomial p).eval t) := by
  let I := uIcc (0:ℝ) 1
  have hG : ContinuousOn (fun t : ℝ => deriv P.base t •
      reciprocalBranchDifferential b p L (P.base t) (P.lift t)) I := by
    have hL₀ (t : ℝ) (ht : t ∈ I) : P.lift t ≠ 0 := by
      intro he
      have h := P.covering_eq t ht
      rw [he,zero_pow b.coverDegree_ne_zero] at h
      exact unbranched_coverEvaluation_ne_zero b p _ (P.avoids_branches t ht) h.symm
    apply P.continuous_velocity.smul
    unfold reciprocalBranchDifferential
    apply (P.continuous_lift.inv₀ hL₀).smul
    apply continuousOn_finsetSum Finset.univ
    intro i _
    have hc : ContinuousOn (fun t : ℝ => periodWeight b i/(P.base t-p i)) I :=
      continuousOn_const.div (P.continuous_base.sub continuousOn_const) (fun t ht =>
        sub_ne_zero.mpr (fun h => P.avoids_branches t ht ⟨i,h.symm⟩))
    exact hc.smul (continuousOn_const (c := (ContinuousLinearMap.proj i).comp L))
  have hOp : (∫ t in (0:ℝ)..1, deriv P.base t • reciprocalBranchDifferential b
        (affineBranchConfiguration p L 0) L (P.base t) (u (0,P.base t)*P.lift t)) =
      ∫ t in (0:ℝ)..1, deriv P.base t • reciprocalBranchDifferential b
        p L (P.base t) (P.lift t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [affineBranchConfiguration_zero,hOne t ht,one_mul]
  rw [hOp,ContinuousLinearMap.intervalIntegral_apply hG.intervalIntegrable v]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [smul_apply,smul_eq_mul,reciprocalBranchDifferential_apply,
    periodVelocityPolynomial_eval_divisor b p (L v) (P.base t) (P.avoids_branches t ht)]

omit [NormedSpace ℂ E] [ProperSpace E] in
theorem CoverIntervalPath.transportedPeriod_zero
    (P : CoverIntervalPath b p) (u : E × ℂ → ℂ)
    (hOne : ∀ t ∈ uIcc (0:ℝ) 1, u (0,P.base t) = 1) :
    P.transportedPeriod u 0 = P.integral (fun _ => 1) := by
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [hOne t ht,one_mul,one_div]

#print axioms CoverIntervalPath.transportedPeriodDerivative_zero_apply
#print axioms CoverIntervalPath.transportedPeriod_zero

end

end Mumford.CyclicPeriodField
