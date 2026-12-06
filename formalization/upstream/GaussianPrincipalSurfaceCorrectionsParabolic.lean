import MumfordUpstream.Mumford1969ClassicalTheory
import MumfordUpstream.GaussianSurfacePathCoefficient
import MumfordUpstream.GaussianHilbertSelectedSheet
import MumfordUpstream.GaussianSurfaceMonodromyApplication
import MumfordUpstream.GaussianQuotientRationalConnectivityFromConic
import MumfordUpstream.CurveHilbertCoverCompactificationProof
import MumfordUpstream.GaussianSurfaceCorrectionApplicationParabolic

/-! The covering coefficients from the actual compact Hilbert
correspondences split the odd quotient of the marked Gaussian family. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Polynomial
open Mumford.Betti Mumford.Cubic Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.CurveFiberStalk Mumford.MumfordSquare
open MumfordUpstream.CurveProjectiveHilbertFamilies MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)

private abbrev W := schemeComplexPointsFunctor.obj Y.W.toOver
private abbrev X (b : ℂ[X]) := gaussianPrincipalTotalSpace Y b
private abbrev U (b : ℂ[X]) := (Opens.toTopCat (X Y b)).obj (gaussianPrincipalMarkedOpen Y b)
private abbrev f (b : ℂ[X]) := gaussianPrincipalRestrictedMap Y b
private abbrev ST {A : TopCat.{0}} (s : A) := rationalStalkFunctor s

local instance gaussianPrincipalParabolicAmbientPaths : LocallyPathConnectedSpace (W Y) :=
  ChartLocalContractible.locallyPathConnectedSpace_of_chartedSpace Y.W.analyticModel Y.W.analyticSpace
local instance gaussianPrincipalParabolicAmbientContractible : StronglyLocallyContractibleSpace (W Y) :=
  ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace Y.W.analyticModel Y.W.analyticSpace
local instance gaussianPrincipalParabolicAmbientMetrizable : MetrizableSpace (W Y) :=
  inferInstanceAs (MetrizableSpace Y.W.analyticSpace)

local instance gaussianPrincipalParabolicTotalPaths (b : ℂ[X]) : LocallyPathConnectedSpace (X Y b) :=
  (gaussianPrincipalTotalOpen Y b).isOpenEmbedding.locallyPathConnectedSpace
local instance gaussianPrincipalParabolicTotalContractible (b : ℂ[X]) : StronglyLocallyContractibleSpace (X Y b) :=
  (gaussianPrincipalTotalOpen Y b).isOpenEmbedding.stronglyLocallyContractibleSpace
local instance gaussianPrincipalParabolicTotalMetrizable (b : ℂ[X]) : MetrizableSpace (X Y b) :=
  (gaussianPrincipalTotalOpen Y b).isOpenEmbedding.isEmbedding.metrizableSpace

local instance gaussianPrincipalParabolicMarkedPaths (b : ℂ[X]) : LocallyPathConnectedSpace (U Y b) :=
  (gaussianPrincipalMarkedOpen Y b).isOpenEmbedding.locallyPathConnectedSpace
local instance gaussianPrincipalParabolicMarkedContractible (b : ℂ[X]) : StronglyLocallyContractibleSpace (U Y b) :=
  (gaussianPrincipalMarkedOpen Y b).isOpenEmbedding.stronglyLocallyContractibleSpace
local instance gaussianPrincipalParabolicMarkedMetrizable (b : ℂ[X]) : MetrizableSpace (U Y b) :=
  (gaussianPrincipalMarkedOpen Y b).isOpenEmbedding.isEmbedding.metrizableSpace

private abbrev S (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange
private abbrev J (b : ℂ[X]) := injectiveResolution (constantRationalSheaf (X Y b))
private abbrev I (b : ℂ[X]) := injectiveResolution (constantRationalSheaf (U Y b))

theorem gaussianMarkedCorrections_of_realized_surfaces_and_parabolicReadout
    (moving : GeometricConiveauPullbackInDegreeFive) (hp : Function.Injective p)
    (hW : Y.W.complexDimension = 5)
    {d g : ℂ[X]} (hd : d ≠ 0) (hg : g ≠ 0) (hdg : d ∣ g)
    (hSd : Smooth (Y.parameter.left ∣_ S d)) (hSg : Smooth (Y.parameter.left ∣_ S g))
    (hId : GaussianIntegralPrincipalFibres Y d) (hIg : GaussianIntegralPrincipalFibres Y g)
    (hCd : ContractibleProductChartBasis (f Y d))
    (hMd : ContractibleProductChartBasis (gaussianPrincipalMarkedInclusion Y d ≫ f Y d))
    (hCg : ContractibleProductChartBasis (f Y g))
    (hMg : ContractibleProductChartBasis (gaussianPrincipalMarkedInclusion Y g ≫ f Y g))
    (hProducts : Mumford.CurveFiberStalk.HasBasePreservingProductCharts (f Y d))
    (c : ℂ) (hc : d.eval c ≠ 0) (F : GaussianSmoothFibre Y c)
    (c' : ℂ) (hc' : g.eval c' ≠ 0) (F' : GaussianSmoothFibre Y c')
    {n : ℕ} (Z : Fin n → DimensionCycleSupport F.F 2)
    (hSpan : Submodule.span ℚ (Set.range (fun i => gaussianActualFibreOddRestriction Y c F (Z i).rationalCycleClass)) = ⊤)
    (hD : ∀ i, ∃ M : GaussianSurfaceMultisection Y F g (Z i), GaussianSurfaceMultisectionRetainsAnchor Y M)
    (parabolicity : GaussianCompactParabolicReadout Y g (gaussianCompactResolution Y))
    (realize : ∀ {g : ℂ[X]} (hg : g ≠ 0)
      (_ : Smooth (Y.parameter.left ∣_ S g)) (_ : GaussianIntegralPrincipalFibres Y g)
      {c : ℂ} {F : GaussianSmoothFibre Y c} {Z : DimensionCycleSupport F.F 2}
      (D : GaussianSurfaceMultisection Y F g Z), Nonempty (GaussianHilbertRealizedSurface Y hg D)) :
    GaussianMarkedRestrictionCorrections Y g := by
  classical
  let M (i : Fin n) : GaussianSurfaceMultisection Y F g (Z i) := (hD i).choose
  let R (i : Fin n) : GaussianHilbertRealizedSurface Y hg (M i) := (realize hg hSg hIg (M i)).some
  let C (i : Fin n) : GaussianSurfaceCover g := (M i).completion.cover hg
  let u (i : Fin n) : GaussianSurfaceAction Y g (C i) := (R i).lift.action
  let b₀ := gaussianPrincipalFinitePoint_underlying_mem d c hc
  let b₁ := gaussianPrincipalFinitePoint_underlying_mem g c' hc'
  let b₁d := gaussianPrincipalParameterOpen_le_of_dvd hdg b₁
  let a := gaussianAnalyticFibreParameter d c b₀
  let s := gaussianAnalyticFibreParameter g c' b₁
  obtain ⟨E₀,E,e₀,e⟩ := exists_gaussianOddCoefficientFibreEquiv Y d c b₀ F (J Y d) (I Y d) hCd hMd
  let t (i : Fin n) := (Z i).rationalCycleClass
  let w (i : Fin n) := E₀.symm (t i)
  let v (i : Fin n) := (ST a).map (gaussianCompactFourToOdd Y d) (w i)
  have hv : Submodule.span ℚ (Set.range v) = ⊤ :=
    gaussianOddStalk_span_of_surfaceBasis Y d c b₀ F t hSpan E₀ E e
  obtain ⟨Md⟩ := gaussianClassicalLocalSystemMonodromy classicalLocalSystemMonodromy d hd
  obtain ⟨Mg⟩ := gaussianClassicalLocalSystemMonodromy classicalLocalSystemMonodromy g hg
  let hLd := gaussianOddCoefficientLocalSystem Y d hCd hMd
  let h4 := gaussianCompactR4_hasLocalGermBasis Y d hCd
  let Td := Md.transport (gaussianOddCoefficient Y d) hLd
  let τ := Md.transport (flatFamilyR4 (f Y d)) h4
  obtain ⟨E₁,Ed,e₁,ed⟩ := exists_gaussianOddCoefficientFibreEquiv Y d c' b₁d F' (J Y d) (I Y d) hCd hMd
  obtain ⟨Eg₀,Eg,eg₀,egq⟩ := exists_gaussianOddCoefficientFibreEquiv Y g c' b₁ F' (J Y g) (I Y g) hCg hMg
  have eg (x : (ST s).obj (flatFamilyR4 (f Y g))) :
      Eg ((ST s).map (gaussianCompactFourToOdd Y g) x) =
      gaussianActualFibreOddRestriction Y c' F'
        (flatHilbertFibreReadout (f Y g) (J Y g) s F'.F (gaussianSmoothFibreAnalyticComparison Y g c' b₁ F') x) :=
    (egq x).trans (congrArg (gaussianActualFibreOddRestriction Y c' F') (eg₀ x))
  have hPath (i : Fin n) : ∃ r : Path.Homotopic.Quotient a (gaussianPrincipalParameterInclusionOfDvd hdg s),
      (gaussianOddCoefficientStalkIso Y hdg s).hom (Td.along r (v i)) ∈
        ((ST s).map (gaussianSurfaceOddCoefficient Y g (C i) (u i))).hom.range := by
    obtain ⟨z,hz⟩ := exists_gaussianSurfaceMultisectionSheet hg (M i) s
    have hAnchor : flatHilbertFibreReadout (f Y d) (J Y d) a F.F
        (gaussianSmoothFibreAnalyticComparison Y d c b₀ F) (w i) =
        F.F.rationalCycleClass 2 (Finsupp.single (Z i) 1) :=
      calc
        _ = E₀ (w i) := (e₀ (w i)).symm
        _ = t i := E₀.apply_symm_apply (t i)
        _ = _ := by simp only [F.F.rationalCycleClass_single, one_smul, t]
    exact exists_gaussianSurfacePathCoefficient Y hg hdg hW hSd hId hCd hMd hProducts
      τ (Md.continuation _ h4) Td (Md.continuation _ hLd)
      c c' hc b₁ F F' (Z i) (M i) (hD i).choose_spec (R i) z hz (w i) hAnchor E₁ Ed Eg e₁ ed eg
  have split := gaussianSurfaceCoefficientSplit_of_hilbert_paths Y C u hd hg hdg s
    fundamentalGroupSurjectionAfterFiniteRemoval Md Mg hCd hMd hCg hMg a v hv hPath
  have hRC := gaussianQuotientFamily_rationallyConnected_of_conic Y hp
  exact gaussianMarkedCorrections_of_compactSurfaceActions_and_parabolicReadout Y g hg
    parabolicity moving coniveauThreeOfRationalConnectivity hRC hW hCg hMg c' hc' F' C u
    (fun i => (M i).completion.E) (fun i => (R i).correspondence) (fun i => (R i).proper)
    (fun i => (R i).lift.comparison) (fun i x => (R i).lift.total x) split

#print axioms gaussianMarkedCorrections_of_realized_surfaces_and_parabolicReadout

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
