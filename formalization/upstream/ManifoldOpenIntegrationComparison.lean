import OAI.AlgebraicTopology.DeRham.Comparison.Manifold
import Mathlib.Geometry.Manifold.Metrizable

/-! Actual de Rham integration on arbitrary charted opens, by the
existing smooth and singular Čech augmentations. -/

namespace MumfordUpstream

open CategoryTheory TopologicalSpace Set
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- A sigma-compact smooth manifold admits the actual integration
comparison using its unrestricted chart-source cover. -/
theorem manifoldOpenIntegration_quasiIso_sigmaCompact_top [SigmaCompactSpace M] :
    QuasiIso (ManifoldOpenIntegration.manifoldOpenIntegration E (⊤ : Opens M)) := by
  let U := Manifold.manifoldChartOpen E M
  have hcover (x : M) : ∃ i, x ∈ U i := ⟨x, mem_chart_source E x⟩
  apply (IntegrationEvaluation.manifoldOpenIntegrationPresheafMap_quasiIso_iff E M (⊤ : Opens M)).mp
  apply CechComplexAugmentation.cechTotalAugmentation_quasiIso_descent U ⊤ (fun _ => le_top)
    (ManifoldOpenIntegration.manifoldOpenIntegrationPresheafMap E M)
  · exact ManifoldCechAugmentationBridge.manifoldPresheafCechAugmentation_quasiIso E M U hcover
  · exact ManifoldSmoothCechComparison.manifoldSmoothCechTopAugmentation_quasiIso E M U hcover
  · apply CechTotal.cechTotalMap_quasiIso_of_intersections
    intro p a
    apply (IntegrationEvaluation.manifoldOpenIntegrationIntersection_quasiIso_iff E M U a).mpr
    exact Manifold.manifoldOpenIntegration_quasiIso_chartOpen E M (a 0) _
      (SmoothCech.cechIntersection_le U a 0)

/-- The comparison applies to intrinsic smooth forms with the same
chain-level integration normalization. -/
theorem smoothSimplexIntegration_quasiIso_sigmaCompact [SigmaCompactSpace M] :
    QuasiIso (SimplexIntegrationCochain.smoothSimplexIntegrationCochainMap E M) := by
  apply (SmoothSimplexDiffeomorph.quasiIso_smoothSimplexIntegration_diffeomorph_iff
    (Manifold.manifoldTopDiffeomorph E M)).mpr
  exact (SmoothSimplexDiffeomorph.quasiIso_manifoldOpenIntegration_iff E (⊤ : Opens M)).mp
    (manifoldOpenIntegration_quasiIso_sigmaCompact_top E M)

/-- The actual integration map on an arbitrary open of a
second-countable finite-dimensional smooth manifold. -/
theorem manifoldOpenIntegration_quasiIso_open [SecondCountableTopology M] (U : Opens M) :
    QuasiIso (ManifoldOpenIntegration.manifoldOpenIntegration E U) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let : LocallyCompactSpace U := U.isOpenEmbedding'.locallyCompactSpace
  exact (SmoothSimplexDiffeomorph.quasiIso_manifoldOpenIntegration_iff E U).mpr
    (smoothSimplexIntegration_quasiIso_sigmaCompact E U)

#print axioms manifoldOpenIntegration_quasiIso_open

end
end MumfordUpstream
