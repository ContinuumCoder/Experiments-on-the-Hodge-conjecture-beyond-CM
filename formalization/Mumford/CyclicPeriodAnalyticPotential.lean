import Mumford.CyclicPeriodPathPotential
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv

/-! A path-independent potential on the unbranched cover is an
analytic primitive in its actual holomorphic covering charts. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology Set Metric MeasureTheory

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

structure UnbranchedAnalyticDisk (b : CoverType) (p : IncidenceIndex → ℂ) where
  center : ℂ
  radius : ℝ
  radius_pos : 0 < radius
  root : ℂ → ℂ
  root_analytic : ∀ t ∈ Metric.ball center radius, AnalyticAt ℂ root t
  avoids_branches : ∀ t ∈ Metric.ball center radius, t ∉ Set.range p
  covering_eq : ∀ t ∈ Metric.ball center radius,
    (root t)^b.coverDegree = (coverBranchPolynomial b p).eval t

namespace UnbranchedAnalyticDisk

variable {b : CoverType} {p : IncidenceIndex → ℂ} (D : UnbranchedAnalyticDisk b p)

theorem root_ne_zero {t : ℂ} (ht : t ∈ Metric.ball D.center D.radius) : D.root t ≠ 0 := by
  intro h
  have hC := D.covering_eq t ht
  rw [h,zero_pow b.coverDegree_ne_zero] at hC
  exact unbranched_coverEvaluation_ne_zero b p t (D.avoids_branches t ht) hC.symm

def point (t : ℂ) (ht : t ∈ Metric.ball D.center D.radius) : unbranchedCover b p :=
  ⟨(t,D.root t),D.avoids_branches t ht,D.covering_eq t ht⟩

private def segmentComplex (z s : ℂ) : ℂ := D.center+s*(z-D.center)

private theorem segmentComplex_hasDerivAt (z s : ℂ) :
    HasDerivAt (D.segmentComplex z) (z-D.center) s := by
  change HasDerivAt (fun x : ℂ => D.center+x*(z-D.center)) (z-D.center) s
  simpa only [id_eq,one_mul] using! ((hasDerivAt_id s).mul_const (z-D.center)).const_add D.center

private def segmentBase (z : ℂ) (s : ℝ) : ℂ := D.segmentComplex z (s:ℂ)

private theorem segmentBase_hasDerivAt (z : ℂ) (s : ℝ) :
    HasDerivAt (D.segmentBase z) (z-D.center) s :=
  (D.segmentComplex_hasDerivAt z (s:ℂ)).comp_ofReal

private theorem segmentBase_mem (z : ℂ) (hz : z ∈ Metric.ball D.center D.radius)
    (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) : D.segmentBase z s ∈ Metric.ball D.center D.radius := by
  rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] at hs
  rw [Metric.mem_ball] at hz ⊢
  rw [dist_eq_norm,segmentBase,segmentComplex,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hs.1,←dist_eq_norm]
  exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_right hs.2 dist_nonneg).trans_eq (one_mul _)) hz

private def segment (z : ℂ) (hz : z ∈ Metric.ball D.center D.radius) : CoverIntervalPath b p := by
  have hC : Continuous (D.segmentBase z) := continuous_iff_continuousAt.mpr
    (fun s => (D.segmentBase_hasDerivAt z s).continuousAt)
  have hRoot : ContinuousOn D.root (Metric.ball D.center D.radius) :=
    fun z hz => (D.root_analytic z hz).continuousAt.continuousWithinAt
  refine { start := D.point D.center (Metric.mem_ball_self D.radius_pos)
           finish := D.point z hz
           base := D.segmentBase z
           lift := D.root ∘ D.segmentBase z
           start_eq := by simp [segmentBase,segmentComplex,point]
           finish_eq := by simp [segmentBase,segmentComplex,point]
           continuous_base := hC.continuousOn
           continuous_lift := hRoot.comp hC.continuousOn (D.segmentBase_mem z hz)
           differentiable_base := fun s _ =>
             (D.segmentBase_hasDerivAt z s).differentiableAt.differentiableWithinAt
           continuous_velocity := ?_
           avoids_branches := fun s hs => D.avoids_branches _ (D.segmentBase_mem z hz s hs)
           covering_eq := fun s hs => D.covering_eq _ (D.segmentBase_mem z hz s hs) }
  have hD : deriv (D.segmentBase z) = fun _ : ℝ => z-D.center :=
    funext (fun s => (D.segmentBase_hasDerivAt z s).deriv)
  rw [hD]
  exact continuousOn_const

private theorem segment_period_eq_sub (q P : ℂ → ℂ) (z : ℂ)
    (hz : z ∈ Metric.ball D.center D.radius)
    (hQ : ContinuousOn q (Metric.ball D.center D.radius))
    (hP : ∀ t ∈ Metric.ball D.center D.radius, HasDerivAt P (q t / D.root t) t) :
    (D.segment z hz).integral q = P z-P D.center := by
  let γ := D.segmentBase z
  have hCont : Continuous γ := continuous_iff_continuousAt.mpr (fun s => (D.segmentBase_hasDerivAt z s).continuousAt)
  have hRoot : ContinuousOn D.root (Metric.ball D.center D.radius) :=
    fun w hw => (D.root_analytic w hw).continuousAt.continuousWithinAt
  let f' (s : ℝ) := (z-D.center)*(q (γ s) / D.root (γ s))
  have hDeriv (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) : HasDerivAt (P ∘ γ) (f' s) s := by
    have h₀ : HasDerivAt P (q (γ s) / D.root (γ s)) (D.segmentComplex z (s:ℂ)) :=
      hP (γ s) (D.segmentBase_mem z hz s hs)
    have h := HasDerivAt.comp (h := D.segmentComplex z) (s:ℂ) h₀ (D.segmentComplex_hasDerivAt z (s:ℂ))
    change HasDerivAt (fun t : ℝ => P (D.segmentComplex z (t:ℂ))) (f' s) s
    simpa only [f',Function.comp_apply,mul_comm] using! h.comp_ofReal
  have hC : ContinuousOn f' (uIcc (0:ℝ) 1) := continuousOn_const.mul
    ((hQ.comp hCont.continuousOn (D.segmentBase_mem z hz)).div
      (hRoot.comp hCont.continuousOn (D.segmentBase_mem z hz))
      (fun s hs => D.root_ne_zero (D.segmentBase_mem z hz s hs)))
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hC.intervalIntegrable
  have hIntegral : (D.segment z hz).integral q = ∫ s in (0:ℝ)..1, f' s := by
    unfold CoverIntervalPath.integral
    apply intervalIntegral.integral_congr
    intro s _
    change deriv γ s * (q (γ s)/D.root (γ s)) = f' s
    rw [(D.segmentBase_hasDerivAt z s).deriv]
  rw [hIntegral,hI]
  simp [γ,segmentBase,segmentComplex]

end UnbranchedAnalyticDisk

/-- A single-valued period potential on the unbranched curve is an
analytic primitive of the indicated differential in every disk chart. -/
theorem exists_unbranched_analytic_primitive_of_closed_periods_zero (b : CoverType) (p : IncidenceIndex → ℂ)
    (q : ℂ → ℂ) (hQ : DifferentiableOn ℂ q (Set.range p)ᶜ)
    (hZero : ∀ x : unbranchedCover b p, ∀ c : ℂ, CoverPeriodChain q x x c → c = 0) :
    ∃ U : unbranchedCover b p → ℂ, ∀ D : UnbranchedAnalyticDisk b p,
      ∃ G : ℂ → ℂ, ∀ t, ∀ ht : t ∈ Metric.ball D.center D.radius,
        U (D.point t ht) = G t ∧ HasDerivAt G (q t / D.root t) t := by
  obtain ⟨U,hU⟩ := exists_unbranched_potential_of_closed_periods_zero b p q hZero
  refine ⟨U, fun D => ?_⟩
  let B := Metric.ball D.center D.radius
  have hQB : DifferentiableOn ℂ q B := hQ.mono D.avoids_branches
  have hDB : DifferentiableOn ℂ D.root B := fun t ht =>
    (D.root_analytic t ht).differentiableAt.differentiableWithinAt
  obtain ⟨P,hP⟩ := (hQB.div hDB (fun _ ht => D.root_ne_zero ht)).isExactOn_ball
  let x := D.point D.center (Metric.mem_ball_self D.radius_pos)
  let c := U x-P D.center
  refine ⟨fun t => P t+c,fun t ht => ⟨?_,(hP t ht).add_const c⟩⟩
  have he := hU (D.segment t ht)
  rw [D.segment_period_eq_sub q P t ht hQB.continuousOn hP] at he
  change U (D.point t ht) - U x = P t - P D.center at he
  dsimp only [c]
  linear_combination he

#print axioms exists_unbranched_analytic_primitive_of_closed_periods_zero

end

end Mumford.CyclicPeriodField
