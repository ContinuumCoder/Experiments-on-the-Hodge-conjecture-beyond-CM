import MumfordUpstream.ClassicalLocalSystemMonodromy
import MumfordUpstream.GaussianCoefficientMonodromyTransport
import MumfordUpstream.GaussianHilbertCoverSurjectivity
import MumfordUpstream.GaussianOddCoefficientFibre

/-! Specialize classical monodromy to the actual Gaussian parameter
open, and obtain transport on its compact degree-four coefficient. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory TopologicalSpace
open Mumford.Cubic Mumford.DeligneIntersectionComplex Mumford.FiberLocalSystem
open Mumford.SimplyConnectedLocalSheaf
open MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev B := schemeComplexPointsFunctor.obj compactPeriodParameterLine
private abbrev S (g : ℂ[X]) := (Opens.toTopCat B).obj (gaussianPrincipalAnalyticParameter g)

theorem gaussianPrincipalParameter_stronglyLocallyContractible (g : ℂ[X]) :
    StronglyLocallyContractibleSpace (S g) := by
  let h := schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion (gaussianPrincipalParameterOpenOver g)
  let e : S g ≃ₜ {z : ℂ // g.eval z ≠ 0} :=
    h.isEmbedding.toHomeomorph.symm.trans (gaussianPrincipalParameterHomeomorph g)
  have hOpen : IsOpen {z : ℂ | g.eval z ≠ 0} := isOpen_ne_fun g.continuous continuous_const
  let : StronglyLocallyContractibleSpace ℂ :=
    StronglyLocallyContractibleSpace.of_bases (fun x => Metric.nhds_basis_ball)
      (fun x r hr => (convex_ball x r).contractibleSpace ⟨x, Metric.mem_ball_self hr⟩)
  let : StronglyLocallyContractibleSpace {z : ℂ // g.eval z ≠ 0} := hOpen.stronglyLocallyContractibleSpace
  exact e.isOpenEmbedding.stronglyLocallyContractibleSpace

theorem gaussianClassicalLocalSystemMonodromy
    (monodromy : ClassicalLocalSystemMonodromy) (g : ℂ[X]) (hg : g ≠ 0) :
    Nonempty (LocalSystemMonodromy (S g)) := by
  let : PathConnectedSpace (S g) := gaussianPrincipalAnalyticParameter_pathConnected g hg
  let : LocallyPathConnectedSpace (S g) := gaussianPrincipalParameter_locallyPathConnected g
  let : StronglyLocallyContractibleSpace (S g) := gaussianPrincipalParameter_stronglyLocallyContractible g
  exact monodromy (S g)

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X])

theorem gaussianCompactR4_hasLocalGermBasis
    (h : ContractibleProductChartBasis (gaussianPrincipalRestrictedMap Y g)) :
    HasLocalGermBasis (flatFamilyR4 (gaussianPrincipalRestrictedMap Y g)) := by
  let X := gaussianPrincipalTotalSpace Y g
  let W := schemeComplexPointsFunctor.obj Y.W.toOver
  let : LocallyPathConnectedSpace W :=
    ChartLocalContractible.locallyPathConnectedSpace_of_chartedSpace Y.W.analyticModel Y.W.analyticSpace
  let : StronglyLocallyContractibleSpace W :=
    ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace Y.W.analyticModel Y.W.analyticSpace
  let : MetrizableSpace W := inferInstanceAs (MetrizableSpace Y.W.analyticSpace)
  let : LocallyPathConnectedSpace X := (gaussianPrincipalTotalOpen Y g).isOpenEmbedding.locallyPathConnectedSpace
  let : StronglyLocallyContractibleSpace X :=
    (gaussianPrincipalTotalOpen Y g).isOpenEmbedding.stronglyLocallyContractibleSpace
  let : MetrizableSpace X := (gaussianPrincipalTotalOpen Y g).isOpenEmbedding.isEmbedding.metrizableSpace
  let : LocallyPathConnectedSpace (S g) := gaussianPrincipalParameter_locallyPathConnected g
  exact directImage_hasLocalGermBasis (gaussianPrincipalRestrictedMap Y g)
    (CategoryTheory.injectiveResolution (constantRationalSheaf X)) 4 h

#print axioms gaussianClassicalLocalSystemMonodromy
#print axioms gaussianCompactR4_hasLocalGermBasis

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
