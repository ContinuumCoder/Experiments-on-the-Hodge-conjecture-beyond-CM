import MumfordUpstream.GaussianOddFibreOpenCompatibility
import MumfordUpstream.GaussianOddSurfaceBasis
import MumfordUpstream.GaussianClassicalLocalSystems
import MumfordUpstream.LocalSystemTransportNaturality

/-! The compact cycle-class transport and the odd coefficient transport
agree on the same Gaussian fibre after restricting the parameter open. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open AlgebraicGeometry
open Mumford.Betti Mumford.Cubic Mumford.DeligneIntersectionComplex
open Mumford.CurveDerivedPushforward Mumford.CurveFiberStalk Mumford.FiberBettiStalk
open MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.LocalSystemTransportNaturality
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped Polynomial

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private abbrev S (u : ℂ[X]) := TopCat.of (gaussianPrincipalAnalyticParameter u)
private abbrev ST {A : TopCat.{0}} (s : A) := rationalStalkFunctor s

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)

private abbrev X (u : ℂ[X]) := gaussianPrincipalTotalSpace Y u
private abbrev f (u : ℂ[X]) := gaussianPrincipalRestrictedMap Y u
private abbrev W := schemeComplexPointsFunctor.obj Y.W.toOver
private abbrev totalOpen (u : ℂ[X]) := gaussianPrincipalTotalOpen Y u
private abbrev J (u : ℂ[X]) := injectiveResolution (constantRationalSheaf (X Y u))

local instance oddHilbertAmbientLocallyContractible : StronglyLocallyContractibleSpace (W Y) :=
  ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace Y.W.analyticModel Y.W.analyticSpace

local instance oddHilbertAmbientMetrizable : MetrizableSpace (W Y) :=
  inferInstanceAs (MetrizableSpace Y.W.analyticSpace)

local instance oddHilbertTotalLocallyContractible (u : ℂ[X]) :
    StronglyLocallyContractibleSpace (X Y u) := (totalOpen Y u).isOpenEmbedding.stronglyLocallyContractibleSpace

local instance oddHilbertTotalMetrizable (u : ℂ[X]) :
    MetrizableSpace (X Y u) := (totalOpen Y u).isOpenEmbedding.isEmbedding.metrizableSpace

variable {d g : ℂ[X]} (h : d ∣ g) (c : ℂ)
  (hd : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ (gaussianPrincipalParameterOpen d).opensRange)
  (hg : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ (gaussianPrincipalParameterOpen g).opensRange)
  (F : GaussianSmoothFibre Y c)

private abbrev s (u : ℂ[X])
    (hu : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ (gaussianPrincipalParameterOpen u).opensRange) :
    S u := gaussianAnalyticFibreParameter u c hu

private abbrev β (u : ℂ[X])
    (hu : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ (gaussianPrincipalParameterOpen u).opensRange) :
    F.F.analyticSpace ≃ₜ fiberSpace (f Y u) (s c u hu) :=
  gaussianSmoothFibreAnalyticComparison Y u c hu F

private abbrev readout (u : ℂ[X])
    (hu : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ (gaussianPrincipalParameterOpen u).opensRange) :
    directImageStalk (f Y u) 4 (s c u hu) ⟶ F.F.rationalCohomology 4 :=
  flatHilbertFibreReadout (f Y u) (J Y u) (s c u hu) F.F (β Y c F u hu)

/-- Transport a compact class on the larger principal open and then take
its odd fibre quotient. This is the same class obtained by transporting
its odd stalk coefficient and restricting to the smaller open. -/
theorem gaussianOddHilbertTransport
    (e₀ : (ST (s c d hd)).obj (flatFamilyR4 (f Y d)) ≃ₗ[ℚ] F.F.rationalCohomology 4)
    (ed : (ST (s c d hd)).obj (gaussianOddCoefficient Y d) ≃ₗ[ℚ] gaussianActualFibreOddSpace Y c F)
    (eg : (ST (s c g hg)).obj (gaussianOddCoefficient Y g) ≃ₗ[ℚ] gaussianActualFibreOddSpace Y c F)
    (h₀ : ∀ z, e₀ z = readout Y c F d hd z)
    (hdOdd : ∀ z, ed ((ST (s c d hd)).map (gaussianCompactFourToOdd Y d) z) =
      gaussianActualFibreOddRestriction Y c F (e₀ z))
    (hgOdd : ∀ z, eg ((ST (s c g hg)).map (gaussianCompactFourToOdd Y g) z) =
      gaussianActualFibreOddRestriction Y c F (readout Y c F g hg z))
    (hCompact : ContractibleProductChartBasis (f Y d))
    (hMarked : ContractibleProductChartBasis (gaussianPrincipalMarkedInclusion Y d ≫ f Y d))
    (τ : LocalSystemPathTransport (flatFamilyR4 (f Y d)))
    (T : LocalSystemPathTransport (gaussianOddCoefficient Y d))
    (hτ : IsLocalSectionTransport τ) (hT : IsLocalSectionTransport T)
    {a : S d} (η : Path.Homotopic.Quotient a (s c d hd))
    (w : (ST a).obj (flatFamilyR4 (f Y d))) :
    eg ((gaussianOddCoefficientStalkIso Y h (s c g hg)).hom
      (T.along η ((ST a).map (gaussianCompactFourToOdd Y d) w))) =
    gaussianActualFibreOddRestriction Y c F (readout Y c F d hd (τ.along η w)) := by
  let : LocallyPathConnectedSpace (S d) := gaussianPrincipalParameter_locallyPathConnected d
  let hLoc : LocallyConnectedSpace (S d) := inferInstance
  let u := gaussianCompactFourToOdd Y d
  let v := T.along η ((ST a).map u w)
  have hCompactBasis := gaussianCompactR4_hasLocalGermBasis Y d hCompact
  have hOddBasis := @gaussianOddCoefficient_hasLocalGermBasis p Y d hLoc hCompact hMarked
  have hNat : (ST (s c d hd)).map u (τ.along η w) = v :=
    @transport_natural_morphism (S d) hLoc _ _ u hCompactBasis hOddBasis τ T hτ hT _ _ η w
  have hRead (z : (ST (s c d hd)).obj (flatFamilyR4 (f Y d))) :
      ed ((ST (s c d hd)).map u z) =
        gaussianActualFibreOddRestriction Y c F (readout Y c F d hd z) :=
    (hdOdd z).trans (congrArg (gaussianActualFibreOddRestriction Y c F) (h₀ z))
  calc
    _ = ed v := gaussianOddCoefficientStalkIso_readout Y h c hd hg F ed eg hRead hgOdd v
    _ = ed ((ST (s c d hd)).map u (τ.along η w)) := congrArg ed hNat.symm
    _ = _ := hRead _

#print axioms gaussianOddHilbertTransport

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
