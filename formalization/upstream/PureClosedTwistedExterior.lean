import MumfordUpstream.BettiPushforward
import OAI.Analysis.HodgeTheory.Decomposition.ChartCoefficientFaithful
import OAI.Analysis.HodgeTheory.Decomposition.ComplexRotationDifferentials
import OAI.Analysis.HodgeTheory.Decomposition.InfinitesimalTypeEigen
import OAI.Analysis.HodgeTheory.Decomposition.LocalLaplacianLocality
import OAI.Analysis.DifferentialForms.Manifold.ComplexLinearity
import OAI.Analysis.DifferentialForms.Manifold.ManifoldBidegree

/-! The twisted exterior derivative vanishes on a closed form of pure
bidegree, by the exact infinitesimal rotation character in the atlas. -/

namespace Mumford.Betti

open OAI.Analysis.DifferentialForms.Manifold.Algebra
open OAI.Analysis.DifferentialForms.Manifold.Basic
open OAI.Analysis.DifferentialForms.Manifold.ComplexLinearity
open OAI.Analysis.DifferentialForms.Manifold.ManifoldBidegree
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.EuclideanMetric.CM.Construction
open OAI.Analysis.HodgeTheory.Decomposition.ComplexRotationDifferentials.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.CovectorSymbolAction.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.EuclideanForms.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.InfinitesimalTypeEigen.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.LocalLaplacianLocality.Constructions
open scoped Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 1800000

/-- A closed pure form has vanishing twisted exterior derivative on
every Euclidean projective chart, in any degree. -/
theorem twistedExteriorDerivative_eq_zero_of_pureClosed (X : Variety) (p q : ℕ)
    (e : OpenPartialHomeomorph X.analyticSpace X.analyticModel) (he : e ∈ atlas X.analyticModel X.analyticSpace)
    (a : SmoothManifoldForm X.analyticModel X.analyticSpace (p + q))
    (ha : HasManifoldBidegree X.analyticModel X.analyticSpace p q a.val)
    (hd : SmoothManifoldForm.d a = 0)
    {z : varietyEuclideanModel X} (hz : z ∈ varietyEuclideanDomain X e) :
    twistedExteriorDerivative (p + q) (ContinuousLinearMap.lsmul ℝ ℂ Complex.I)
      (euclideanChartForm X e (p + q) a.val) z = 0 := by
  let A := euclideanChartForm X e (p + q) a.val
  let γ := Complex.I * ((p : ℂ) - (q : ℂ))
  have haB (y : varietyEuclideanModel X) (hy : y ∈ varietyEuclideanDomain X e) :
      OAI.Analysis.DifferentialForms.Manifold.Bidegree.HasBidegree (varietyEuclideanModel X) p q (A y) := by
    intro u v
    have hy' : varietyEuclideanCoordinates X y ∈ e.target := hy
    have h := ha e he (varietyEuclideanCoordinates X y) hy' u
      (fun i => varietyEuclideanCoordinates X (v i))
    change a.val.inChart e (varietyEuclideanCoordinates X y)
        (fun i => varietyEuclideanCoordinates X ((u : ℂ) • v i)) =
      OAI.Analysis.DifferentialForms.Manifold.Bidegree.bidegreeCharacter p q u *
        a.val.inChart e (varietyEuclideanCoordinates X y) (fun i => varietyEuclideanCoordinates X (v i))
    simpa only [map_smul] using h
  have hRot : (fun y => complexFormRotation (p + q) (A y)) =ᶠ[𝓝 z] γ • A := by
    filter_upwards [(varietyEuclideanDomain X e).isOpen.mem_nhds hz] with y hy
    exact covectorInfinitesimalRotation_pure p q (A y) (haB y hy)
  have hDA : extDeriv A z = 0 := by
    change extDeriv (euclideanChartForm X e (p + q) a.val) z = 0
    rw [← euclideanChartForm_d X e he (p + q) a z hz, hd]
    ext v
    rfl
  have hDRot : extDeriv (fun y => complexFormRotation (p + q) (A y)) z = 0 := by
    rw [extDeriv_congr_of_eventuallyEq (p + q) hRot, extDeriv_complex_smul, hDA, smul_zero]
  have hA := ((euclideanChartForm_smooth X e he (p + q) a).contDiffAt
    ((varietyEuclideanDomain X e).isOpen.mem_nhds hz)).differentiableAt (by simp)
  have h := complexFormRotation_exterior (stdOrthonormalBasis ℝ (varietyEuclideanModel X)).toBasis
    (p + q) A hA
  rw [hDA, hDRot, map_zero, sub_zero, zero_eq_neg] at h
  exact h

#print axioms twistedExteriorDerivative_eq_zero_of_pureClosed

end
end Mumford.Betti
