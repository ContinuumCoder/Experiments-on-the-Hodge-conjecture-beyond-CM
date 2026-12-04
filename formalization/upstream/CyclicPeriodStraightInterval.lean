import MumfordUpstream.CyclicPeriodStraightCubeDerivative
import MumfordUpstream.CyclicPeriodOneSimplexIntegration

/-! The explicit straight path with the branch used by the compact
one-simplex has the usual integral of the chosen local primitive. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Set MeasureTheory Mumford.Cubic Mumford.CyclicPeriodField
open scoped Topology Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable (b : CoverType) (p : IncidenceIndex → ℂ)
variable (D : UnbranchedAnalyticDisk b p) (x y : Metric.ball D.center D.radius)

/-- Forward time on the same straight segment used for the compact simplex. -/
def compactPeriodForwardTime (t : ℝ) : ℂ :=
  (1-t) • x.val + t • y.val

theorem compactPeriodForwardTime_eq_swapped (t : ℝ) :
    compactPeriodForwardTime b p D x y t = t • y.val + (1-t) • x.val := add_comm _ _

theorem compactPeriodForwardTime_sub (t : ℝ) :
    compactPeriodForwardTime b p D x y (1-t) = t • x.val + (1-t) • y.val := by
  unfold compactPeriodForwardTime
  rw [sub_sub_cancel]

theorem compactPeriodForwardTime_hasDerivAt (t : ℝ) :
    HasDerivAt (compactPeriodForwardTime b p D x y) (y.val-x.val) t := by
  have h := compactPeriodReversedTime_hasDerivAt b p D y x t
  have he := funext (compactPeriodForwardTime_eq_swapped b p D x y)
  rwa [← he] at h

theorem compactPeriodForwardTime_mem_ball (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
    compactPeriodForwardTime b p D x y t ∈ Metric.ball D.center D.radius := by
  rw [uIcc_of_le zero_le_one] at ht
  rw [compactPeriodForwardTime_eq_swapped]
  exact compactPeriodReversedTime_mem_ball b p D y x ht

private theorem continuous_compactPeriodForwardTime :
    Continuous (compactPeriodForwardTime b p D x y) :=
  continuous_iff_continuousAt.mpr (fun t => (compactPeriodForwardTime_hasDerivAt b p D x y t).continuousAt)

/-- The original covering-space interval on the chosen Kummer branch. -/
def compactPeriodStraightInterval : CoverIntervalPath b p := by
  have hRoot : ContinuousOn D.root (Metric.ball D.center D.radius) :=
    fun z hz => (D.root_analytic z hz).continuousAt.continuousWithinAt
  exact {
    start := D.point x.val x.property
    finish := D.point y.val y.property
    base := compactPeriodForwardTime b p D x y
    lift := D.root ∘ compactPeriodForwardTime b p D x y
    start_eq := by simp [compactPeriodForwardTime, UnbranchedAnalyticDisk.point]
    finish_eq := by simp [compactPeriodForwardTime, UnbranchedAnalyticDisk.point]
    continuous_base := (continuous_compactPeriodForwardTime b p D x y).continuousOn
    continuous_lift := hRoot.comp
      (continuous_compactPeriodForwardTime b p D x y).continuousOn
      (compactPeriodForwardTime_mem_ball b p D x y)
    differentiable_base := fun t _ =>
      (compactPeriodForwardTime_hasDerivAt b p D x y t).differentiableAt.differentiableWithinAt
    continuous_velocity := by
      rw [show deriv (compactPeriodForwardTime b p D x y) = fun _ : ℝ => y.val-x.val from
        funext (fun t => (compactPeriodForwardTime_hasDerivAt b p D x y t).deriv)]
      exact continuousOn_const
    avoids_branches := fun t ht => D.avoids_branches _ (compactPeriodForwardTime_mem_ball b p D x y t ht)
    covering_eq := fun t ht => D.covering_eq _ (compactPeriodForwardTime_mem_ball b p D x y t ht) }

theorem compactPeriodStraightInterval_deriv (t : ℝ) :
    deriv (compactPeriodStraightInterval b p D x y).base t = y.val-x.val :=
  (compactPeriodForwardTime_hasDerivAt b p D x y t).deriv

private theorem compactPeriodForwardTime_comp_hasDerivAt
    (F : ℂ → ℂ) (c : ℂ) (s : ℝ)
    (hF : HasDerivAt F c (compactPeriodForwardTime b p D x y s)) :
    HasDerivAt (F ∘ compactPeriodForwardTime b p D x y) ((y.val-x.val)*c) s := by
  have h := (hF.hasFDerivAt.restrictScalars ℝ).comp s
    (compactPeriodForwardTime_hasDerivAt b p D x y s).hasFDerivAt
  have h' := h.hasDerivAt
  change HasDerivAt (F ∘ compactPeriodForwardTime b p D x y)
    (((1 : ℝ) • (y.val-x.val))*c) s at h'
  rwa [one_smul] at h'

/-- For every primitive on the chosen analytic disk, the actual straight
covering-space interval evaluates to the difference at its endpoints. -/
theorem compactPeriodStraightInterval_integral_eq_sub
    (q F : ℂ → ℂ) (hq : ContinuousOn q (Metric.ball D.center D.radius))
    (hF : ∀ z ∈ Metric.ball D.center D.radius, HasDerivAt F (q z / D.root z) z) :
    (compactPeriodStraightInterval b p D x y).integral q = F y.val - F x.val := by
  let γ := compactPeriodForwardTime b p D x y
  let f' (s : ℝ) := (y.val-x.val)*(q (γ s) / D.root (γ s))
  have hp (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) : γ s ∈ Metric.ball D.center D.radius :=
    compactPeriodForwardTime_mem_ball b p D x y s hs
  have hC := (continuous_compactPeriodForwardTime b p D x y).continuousOn (s := uIcc (0:ℝ) 1)
  have hRoot : ContinuousOn D.root (Metric.ball D.center D.radius) :=
    fun z hz => (D.root_analytic z hz).continuousAt.continuousWithinAt
  have hc : ContinuousOn f' (uIcc (0:ℝ) 1) := continuousOn_const.mul
    ((hq.comp hC hp).div (hRoot.comp hC hp) (fun _ ht => D.root_ne_zero (hp _ ht)))
  have hd (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) : HasDerivAt (F ∘ γ) (f' s) s :=
    compactPeriodForwardTime_comp_hasDerivAt b p D x y F _ s (hF (γ s) (hp s hs))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  have hIntegral : (compactPeriodStraightInterval b p D x y).integral q = ∫ s in (0:ℝ)..1, f' s := by
    unfold CoverIntervalPath.integral
    apply intervalIntegral.integral_congr
    intro s _
    change deriv (compactPeriodStraightInterval b p D x y).base s *
      (q (γ s) / D.root (γ s)) = _
    rw [compactPeriodStraightInterval_deriv b p D x y s]
  rw [hIntegral, h]
  simp [γ, compactPeriodForwardTime]

section NativeSimplex

open AlgebraicGeometry OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.DeRham.Comparison
open OAI.Analysis.DifferentialForms.Manifold

variable (hp : Function.Injective p)

local notation "X" => (compactPeriodOver b p hp)
local notation "M" => (schemeComplexPoints X)
local notation "E" => RegularSmoothness.NativeModel X

local instance : IsIntegral (X).left := compactPeriodCurve_isIntegral b p hp
local instance straightIntervalNativeSmooth
    (c : CoverType) (r : IncidenceIndex → ℂ) (hr : Function.Injective r) :
    Smooth (compactPeriodOver c r hr).hom := by
  cases c
  · exact compactGaussianStructureMap_smooth r hr
  · exact compactEisensteinStructureMap_smooth r hr

/-- From the interior coefficient of the actual smooth simplex, the
integration cochain evaluates to the exact endpoint difference. -/
theorem compactPeriodStraightSimplex_integration_eq_sub
    (α : Algebra.SmoothManifoldForm E M 1)
    (q F : ℂ → ℂ) (hq : ContinuousOn q (Metric.ball D.center D.radius))
    (hF : ∀ z ∈ Metric.ball D.center D.radius, HasDerivAt F (q z / D.root z) z)
    (hC : ∀ t ∈ Ioo (0 : ℝ) 1,
      let z := t • x.val + (1-t) • y.val
      ManifoldCubeIntegration.manifoldCubePullback
        (ManifoldSimplexCube.manifoldSimplexCube
          (compactPeriodStraightSmoothSimplex b p hp D x y)) α
        (fun _ => t) (fun j => Pi.single j 1) = (x.val-y.val)*(q z/D.root z)) :
    SmoothSimplexIntegration.smoothSimplexIntegration
      (compactPeriodStraightSmoothSimplex b p hp D x y) α = F y.val - F x.val := by
  refine (smoothSimplexIntegration_eq_coverIntervalIntegral_of_Ioo
    (compactPeriodStraightInterval b p D x y) q (compactPeriodStraightSmoothSimplex b p hp D x y)
      α ?_).trans (compactPeriodStraightInterval_integral_eq_sub b p D x y q F hq hF)
  intro t ht
  rw [hC t ht, compactPeriodStraightInterval_deriv]
  change _ = -((y.val-x.val) * (q (compactPeriodForwardTime b p D x y (1-t)) /
    D.root (compactPeriodForwardTime b p D x y (1-t))))
  rw [compactPeriodForwardTime_sub, ← neg_mul, neg_sub]

#print axioms compactPeriodStraightSimplex_integration_eq_sub

end NativeSimplex

#print axioms compactPeriodStraightInterval_deriv
#print axioms compactPeriodStraightInterval_integral_eq_sub

end

end MumfordUpstream.CyclicPeriodCompactCurve
