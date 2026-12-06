import MumfordUpstream.GaussianHilbertTestCoverage
import MumfordUpstream.GaussianParabolicTestDetection
import MumfordUpstream.GaussianParabolicFromCompactTests
import MumfordUpstream.GaussianNormalizedPointTransport
import MumfordUpstream.GaussianHilbertSelectedSheet
import MumfordUpstream.GaussianSurfaceMultisectionSelectedSheet
import MumfordUpstream.CurveProjectiveHilbertDimensionProof

/-! For actual Gaussian Hilbert multisections, the selected surface
classes become compact surface tests for the ordinary first Leray step. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open Mumford.Betti Mumford.Cubic Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.CurveFiberStalk Mumford.FiberLocalSystem Mumford.SimplyConnectedLocalSheaf
open Mumford.CurveConstantExtension
open MumfordUpstream.CurveProjectiveHilbertFamilies MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4600000

private abbrev B := schemeComplexPointsFunctor.obj compactPeriodParameterLine
private abbrev V (g : ℂ[X]) := (Opens.toTopCat B).obj (gaussianPrincipalAnalyticParameter g)
private abbrev S (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange
private abbrev ST {X : TopCat.{0}} (s : X) := rationalStalkFunctor s
private abbrev Op {X : TopCat.{0}} (U : Opens X) := (Opens.toTopCat X).obj U

local instance gaussianDualParabolicDerived (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) :=
  HasDerivedCategory.standard _

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)

private abbrev W := schemeComplexPointsFunctor.obj Y.W.toOver
private abbrev X (g : ℂ[X]) := gaussianPrincipalTotalSpace Y g
private abbrev f (g : ℂ[X]) := gaussianPrincipalRestrictedMap Y g
private abbrev U (g : ℂ[X]) := Op (gaussianPrincipalMarkedOpen Y g)

local instance gaussianDualParabolicAmbientPaths : LocallyPathConnectedSpace (W Y) :=
  ChartLocalContractible.locallyPathConnectedSpace_of_chartedSpace Y.W.analyticModel Y.W.analyticSpace
local instance gaussianDualParabolicAmbientContractible : StronglyLocallyContractibleSpace (W Y) :=
  ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace Y.W.analyticModel Y.W.analyticSpace
local instance gaussianDualParabolicAmbientMetric : MetrizableSpace (W Y) :=
  inferInstanceAs (MetrizableSpace Y.W.analyticSpace)
local instance gaussianDualParabolicTotalPaths (g : ℂ[X]) : LocallyPathConnectedSpace (X Y g) :=
  (gaussianPrincipalTotalOpen Y g).isOpenEmbedding.locallyPathConnectedSpace
local instance gaussianDualParabolicTotalContractible (g : ℂ[X]) : StronglyLocallyContractibleSpace (X Y g) :=
  (gaussianPrincipalTotalOpen Y g).isOpenEmbedding.stronglyLocallyContractibleSpace
local instance gaussianDualParabolicTotalMetric (g : ℂ[X]) : MetrizableSpace (X Y g) :=
  (gaussianPrincipalTotalOpen Y g).isOpenEmbedding.isEmbedding.metrizableSpace
local instance gaussianDualParabolicMarkedPaths (g : ℂ[X]) : LocallyPathConnectedSpace (U Y g) :=
  (gaussianPrincipalMarkedOpen Y g).isOpenEmbedding.locallyPathConnectedSpace
local instance gaussianDualParabolicMarkedContractible (g : ℂ[X]) : StronglyLocallyContractibleSpace (U Y g) :=
  (gaussianPrincipalMarkedOpen Y g).isOpenEmbedding.stronglyLocallyContractibleSpace
local instance gaussianDualParabolicMarkedMetric (g : ℂ[X]) : MetrizableSpace (U Y g) :=
  (gaussianPrincipalMarkedOpen Y g).isOpenEmbedding.isEmbedding.metrizableSpace

private abbrev J (g : ℂ[X]) := injectiveResolution (constantRationalSheaf (X Y g))
private abbrev K (g : ℂ[X]) := injectiveResolution (constantRationalSheaf (U Y g))
private abbrev R8 (g : ℂ[X]) := (DerivedCategory.Plus.homologyFunctor (RationalSheaves (V g)) (8 : ℤ)).obj
  (directImageConstant (f Y g))

/-- The actual compact surface tests obtained from the dual Hilbert
multisections give the parabolic readout needed by the correction. -/
theorem gaussianCompactParabolicReadout_of_dualHilbertTests
    {d k g : ℂ[X]} (hd : d ≠ 0) (hk : k ≠ 0) (hg : g ≠ 0)
    (hdk : d ∣ k) (hkg : k ∣ g) (hW : Y.W.complexDimension = 5)
    (hSd : Smooth (Y.parameter.left ∣_ S d)) (hId : GaussianIntegralPrincipalFibres Y d)
    (hCd : ContractibleProductChartBasis (f Y d))
    (hMd : ContractibleProductChartBasis (gaussianPrincipalMarkedInclusion Y d ≫ f Y d))
    (hPd : HasBasePreservingProductCharts (f Y d))
    (hCg : ContractibleProductChartBasis (f Y g))
    (hMg : ContractibleProductChartBasis (gaussianPrincipalMarkedInclusion Y g ≫ f Y g))
    (c₀ c : ℂ) (hc₀ : d.eval c₀ ≠ 0)
    (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ S g)
    (F₀ : GaussianSmoothFibre Y c₀) (F : GaussianSmoothFibre Y c)
    {I : Type} [Fintype I] (Z : I → DimensionCycleSupport F₀.F 2)
    (hDual : ∀ x : F₀.F.rationalCohomology 4,
      (∀ i, pairing F₀.F 4 4 (by rw [F₀.dimension]) (Z i).rationalCycleClass x = 0) →
      gaussianActualFibreOddRestriction Y c₀ F₀ x = 0)
    (D : ∀ i, GaussianSurfaceMultisection Y F₀ k (Z i))
    (hAnchor : ∀ i, GaussianSurfaceMultisectionRetainsAnchor Y (D i))
    {T : Type} [Fintype T] (R : T → Variety) (a : ∀ j, (R j).toOver ⟶ Y.W.toOver)
    (hDim : ∀ j, (R j).complexDimension = 3)
    (hDom : ∀ j, IsDominant (a j ≫ Y.parameter).left)
    (hSmooth : ∀ j, Smooth ((a j ≫ Y.parameter).left ∣_ S g))
    (hBasis : ∀ j, HasConnectedPreimageBasis ((Opens.map
      (schemeComplexPointsFunctor.map (a j ≫ Y.parameter))).obj (schemeAnalyticOpen compactPeriodParameterLine (S g))).inclusion')
    (hCoverage : GaussianDualTestCovers Y D a g hkg) :
    GaussianCompactParabolicReadout Y g (gaussianCompactResolution Y) := by
  classical
  let hdg := dvd_trans hdk hkg
  let b₀ := gaussianPrincipalFinitePoint_underlying_mem d c₀ hc₀
  let bk := gaussianPrincipalParameterOpen_le_of_dvd hkg hc
  let bd := gaussianPrincipalParameterOpen_le_of_dvd hdg hc
  let s₀ := gaussianAnalyticFibreParameter d c₀ b₀
  let s := gaussianAnalyticFibreParameter g c hc
  let sd := gaussianAnalyticFibreParameter d c bd
  let sk := gaussianAnalyticFibreParameter k c bk
  let _ : LocallyPathConnectedSpace (V d) := gaussianPrincipalParameter_locallyPathConnected d
  obtain ⟨Md⟩ := gaussianClassicalLocalSystemMonodromy classicalLocalSystemMonodromy d hd
  obtain ⟨Mg⟩ := gaussianClassicalLocalSystemMonodromy classicalLocalSystemMonodromy g hg
  let h4 := gaussianCompactR4_hasLocalGermBasis Y d hCd
  let h4g := gaussianCompactR4_hasLocalGermBasis Y g hCg
  let h8 : HasLocalGermBasis (R8 Y d) := directImage_hasLocalGermBasis (f Y d) (J Y d) 8 hCd
  let hq := gaussianOddCoefficientLocalSystem Y d hCd hMd
  let τ := Md.transport (flatFamilyR4 (f Y d)) h4
  let τg := Mg.transport (flatFamilyR4 (f Y g)) h4g
  let τ8 := Md.transport (R8 Y d) h8
  let τq := Md.transport (gaussianOddCoefficient Y d) hq
  obtain ⟨E4,EQ,hE4,hEQ⟩ := exists_gaussianOddCoefficientFibreEquiv Y d c₀ b₀ F₀
    (J Y d) (K Y d) hCd hMd
  let w (i : I) := E4.symm (Z i).rationalCycleClass
  have hw (i : I) : gaussianTestFibreReadout Y d c₀ b₀ F₀ (J Y d) (w i) = (Z i).rationalCycleClass :=
    (hE4 (w i)).symm.trans (E4.apply_symm_apply _)
  have hAnchorRead (i : I) : gaussianTestFibreReadout Y d c₀ b₀ F₀ (J Y d) (w i) =
      F₀.F.rationalCycleClass 2 (Finsupp.single (Z i) 1) := by
    rw [hw, F₀.F.rationalCycleClass_single, one_smul]
  have hSheets (i : I) := exists_gaussianSurfaceMultisectionSheet hk (D i) sk
  choose sheet hSheet using hSheets
  have hPoints (i : I) := GaussianSurfaceMultisection.exists_selectedSheet Y (D i) hk c bk (sheet i) (hSheet i)
  choose t ht hParameter using hPoints
  have hPaths (i : I) := exists_gaussianNormalizedPointTransport Y (D i) (J Y d) τ
    (Md.continuation _ h4) classicalProjectiveHilbertDimension hW hSd hId hCd hPd (hAnchor i)
    hdk c hc₀ bk F (t i) (hParameter i) (w i) (hAnchorRead i)
  choose paths hPath using hPaths
  have hPair (i : I) (x : (ST sd).obj (flatFamilyR4 (f Y d)))
      (hx : ∀ j, (ST s).map (gaussianCompactTestMap Y g R a j) ((gaussianCompactFourStalkIso Y hdg s).hom x) = 0) :
      pairing F.F 4 4 (by rw [F.dimension])
        (gaussianTestFibreReadout Y d c bd F (J Y d) (τ.along (paths i) (w i)))
        (gaussianTestFibreReadout Y d c bd F (J Y d) x) = 0 := by
    have hClass := gaussianHilbertTestSheetCycle_class (D i) c bk F (t i) (hParameter i)
    have hTest := gaussianCompactTestMap_pairing_zero Y g R a c hc F hDim hDom hSmooth
      ((gaussianCompactFourStalkIso Y hdg s).hom x) hx
      (gaussianHilbertTestSheetCycle (D i) c bk F (t i) (hParameter i)) (hCoverage i c hc F (t i) (hParameter i))
    have hRead := ConcreteCategory.congr_hom (gaussianCompactFourStalkIso_readout Y hdg c bd hc F) x
    change gaussianTestFibreReadout Y g c hc F (J Y g) ((gaussianCompactFourStalkIso Y hdg s).hom x) =
      gaussianTestFibreReadout Y d c bd F (J Y d) x at hRead
    rw [hClass, hRead] at hTest
    rw [hPath i]
    exact hTest
  apply gaussianCompactParabolicReadout_of_tests Y g R a (gaussianCompactResolution Y) c hc hCg hMg
    (Mg.frame s) (Mg.finiteCover s) hDim hDom hSmooth hBasis
  intro hN comparison x hx
  apply gaussianOddQuotient_zero_of_compactDualTests Y hdg (J Y d) c₀ c b₀ hc F₀ F hg
    fundamentalGroupSurjectionAfterFiniteRemoval hCd h4 h4g hq τ τg τq τ8
    (Md.continuation _ h4) (Mg.continuation _ h4g) (Md.continuation _ hq) (Md.continuation _ h8)
    _ (gaussianCompactTestMap Y g R a) (fun i => Mg.transport _ (hN i)) hN (fun i => Mg.continuation _ (hN i))
    w paths (fun x hx => hDual x (fun i => hw i ▸ hx i)) EQ _ hPair x hx
  intro x
  exact (hEQ x).trans (congrArg (gaussianActualFibreOddRestriction Y c₀ F₀) (hE4 x))

#print axioms gaussianCompactParabolicReadout_of_dualHilbertTests

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
