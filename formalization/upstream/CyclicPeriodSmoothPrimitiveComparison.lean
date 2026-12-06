import Mumford.CyclicPeriodDiskReplacement
import MumfordUpstream.CyclicPeriodOneSimplexIntegration
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

/-! A chart primitive compares the genuine smooth singular integration
value to the original covering-path integral by its endpoint values. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Set MeasureTheory Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicTopology.DeRham.Comparison
open scoped Manifold ContDiff Simplicial

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Where the smooth singular 1-simplex is represented by a covering
chart interval and the zero-form is the chart primitive, native
integration of its exterior derivative agrees with the actual period. -/
theorem smoothSimplexIntegration_diskPrimitive_eq_coverIntervalIntegral
    {b : CoverType} {p : IncidenceIndex → ℂ} (D : UnbranchedAnalyticDisk b p)
    (P : CoverIntervalPath b p) (q G : ℂ → ℂ)
    (hQ : ContinuousOn q (Metric.ball D.center D.radius))
    (hG : ∀ z ∈ Metric.ball D.center D.radius, HasDerivAt G (q z/D.root z) z)
    (hBase : MapsTo P.base (uIcc (0:ℝ) 1) (Metric.ball D.center D.radius))
    (hStart : P.lift 0 = D.root (P.base 0))
    (ι : ℂ → M)
    (s : (OAI.AlgebraicTopology.Cohomology.Singular.ManifoldSmooth.manifoldSmoothSingularSubcomplex E M).toSSet _⦋1⦌)
    (g : OAI.Analysis.DifferentialForms.Manifold.Algebra.SmoothManifoldForm E M 0)
    (hPath : ∀ t : TopCat.I, (TopCat.of M).toSSetObj₁Equiv s.val t = ι (P.base t.down.val))
    (hValue : ∀ z ∈ Metric.ball D.center D.radius, g (ι z) 0 = G z) :
    SmoothSimplexIntegration.smoothSimplexIntegration s g.d = P.integral q := by
  have h0 : TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of M)).δ 1 s.val) = ι (P.base 0) := by
    rw [← TopCat.toSSetObj₁Equiv_apply_zero]
    exact hPath 0
  have h1 : TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of M)).δ 0 s.val) = ι (P.base 1) := by
    rw [← TopCat.toSSetObj₁Equiv_apply_one]
    exact hPath 1
  have hB0 : P.base 0 ∈ Metric.ball D.center D.radius := hBase left_mem_uIcc
  have hB1 : P.base 1 ∈ Metric.ball D.center D.radius := hBase right_mem_uIcc
  rw [smoothSimplexIntegration_exact_one,h0,h1,hValue _ hB0,hValue _ hB1,
    coverInterval_integral_eq_diskPrimitive D P q G hQ hG hBase (coverInterval_lift_eq_diskRoot D P hBase hStart)]

#print axioms smoothSimplexIntegration_diskPrimitive_eq_coverIntervalIntegral

end

end MumfordUpstream.CyclicPeriodCompactCurve
