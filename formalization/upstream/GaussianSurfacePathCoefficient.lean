import MumfordUpstream.GaussianHilbertRealizedSurface
import MumfordUpstream.GaussianNormalizedPointTransport
import MumfordUpstream.GaussianSurfaceMultisectionSelectedSheet
import MumfordUpstream.GaussianOddHilbertTransport
import MumfordUpstream.CurveProjectiveHilbertDimensionProof

/-! The transported class of one chosen surface belongs to the image
of its own geometric covering coefficient at the comparison fibre. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Polynomial
open Mumford.Betti Mumford.Cubic Mumford.DeligneIntersectionComplex
open Mumford.CurveFiberStalk
open MumfordUpstream.CurveProjectiveHilbertFamilies MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)

private abbrev W := schemeComplexPointsFunctor.obj Y.W.toOver
private abbrev X (b : ℂ[X]) := gaussianPrincipalTotalSpace Y b
private abbrev f (b : ℂ[X]) := gaussianPrincipalRestrictedMap Y b
private abbrev ST {A : TopCat.{0}} (s : A) := rationalStalkFunctor s
private abbrev S (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange

local instance gaussianSurfacePathAmbientPaths : LocallyPathConnectedSpace (W Y) :=
  ChartLocalContractible.locallyPathConnectedSpace_of_chartedSpace Y.W.analyticModel Y.W.analyticSpace
local instance gaussianSurfacePathAmbientContractible : StronglyLocallyContractibleSpace (W Y) :=
  ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace Y.W.analyticModel Y.W.analyticSpace
local instance gaussianSurfacePathAmbientMetrizable : MetrizableSpace (W Y) :=
  inferInstanceAs (MetrizableSpace Y.W.analyticSpace)

local instance gaussianSurfacePathTotalPaths (b : ℂ[X]) : LocallyPathConnectedSpace (X Y b) :=
  (gaussianPrincipalTotalOpen Y b).isOpenEmbedding.locallyPathConnectedSpace
local instance gaussianSurfacePathTotalContractible (b : ℂ[X]) : StronglyLocallyContractibleSpace (X Y b) :=
  (gaussianPrincipalTotalOpen Y b).isOpenEmbedding.stronglyLocallyContractibleSpace
local instance gaussianSurfacePathTotalMetrizable (b : ℂ[X]) : MetrizableSpace (X Y b) :=
  (gaussianPrincipalTotalOpen Y b).isOpenEmbedding.isEmbedding.metrizableSpace

private abbrev J (b : ℂ[X]) := injectiveResolution (constantRationalSheaf (X Y b))
private abbrev V (b : ℂ[X]) := TopCat.of (gaussianPrincipalAnalyticParameter b)
private abbrev L (b : ℂ[X]) := gaussianOddCoefficient Y b
private abbrev R₄ (b : ℂ[X]) := flatFamilyR4 (f Y b)
private abbrev toFourthStalk {A B : TopCat.{0}} (f : A ⟶ B) (s : B)
    (w : directImageStalk f 4 s) :
    (rationalStalkFunctor s).obj (flatFamilyR4 f) := w
private abbrev a (d : ℂ[X]) (c : ℂ) (hc : d.eval c ≠ 0) :=
  gaussianAnalyticFibreParameter d c (gaussianPrincipalFinitePoint_underlying_mem d c hc)
private abbrev s (g : ℂ[X]) (c : ℂ) (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ S g) :=
  gaussianAnalyticFibreParameter g c hc
private abbrev R (b : ℂ[X]) (c : ℂ) (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ S b)
    (F : GaussianSmoothFibre Y c) :=
  flatHilbertFibreReadout (f Y b) (J Y b) (s b c hc) F.F (gaussianSmoothFibreAnalyticComparison Y b c hc F)

theorem exists_gaussianSurfacePathCoefficient
    {d g : ℂ[X]} (hg : g ≠ 0) (hdg : d ∣ g)
    (hW : Y.W.complexDimension = 5)
    (hSmooth : Smooth (Y.parameter.left ∣_ S d))
    (hInt : GaussianIntegralPrincipalFibres Y d)
    (hCompact : ContractibleProductChartBasis (f Y d))
    (hMarked : ContractibleProductChartBasis (gaussianPrincipalMarkedInclusion Y d ≫ f Y d))
    (hProducts : HasBasePreservingProductCharts (f Y d))
    (τ : LocalSystemPathTransport (R₄ Y d)) (hτ : IsLocalSectionTransport τ)
    (T : LocalSystemPathTransport (L Y d)) (hT : IsLocalSectionTransport T)
    (c₀ c₁ : ℂ) (hc₀ : d.eval c₀ ≠ 0) (hc₁ : schemeComplexPoints.underlying (finiteParameterPoint c₁) ∈ S g)
    (F₀ : GaussianSmoothFibre Y c₀) (F₁ : GaussianSmoothFibre Y c₁)
    (Z : DimensionCycleSupport F₀.F 2) (D : GaussianSurfaceMultisection Y F₀ g Z)
    (hAnchor : GaussianSurfaceMultisectionRetainsAnchor Y D)
    (B : GaussianHilbertRealizedSurface Y hg D)
    (z : (D.completion.cover hg).openCurve) (hz : (D.completion.cover hg).ν z = s g c₁ hc₁)
    (w : directImageStalk (f Y d) 4 (a d c₀ hc₀))
    (hw : R Y d c₀ (gaussianPrincipalFinitePoint_underlying_mem d c₀ hc₀) F₀ w =
      F₀.F.rationalCycleClass 2 (Finsupp.single Z 1)) :
    let h := gaussianPrincipalParameterOpen_le_of_dvd hdg hc₁
    let t := s g c₁ hc₁
    let t' := s d c₁ h
    ∀ (e₀ : (ST t').obj (R₄ Y d) ≃ₗ[ℚ] F₁.F.rationalCohomology 4)
      (ed : (ST t').obj (L Y d) ≃ₗ[ℚ] gaussianActualFibreOddSpace Y c₁ F₁)
      (eg : (ST t).obj (L Y g) ≃ₗ[ℚ] gaussianActualFibreOddSpace Y c₁ F₁),
      (∀ z, e₀ z = R Y d c₁ h F₁ z) →
      (∀ z, ed ((ST t').map (gaussianCompactFourToOdd Y d) z) =
        gaussianActualFibreOddRestriction Y c₁ F₁ (e₀ z)) →
      (∀ z, eg ((ST t).map (gaussianCompactFourToOdd Y g) z) =
        gaussianActualFibreOddRestriction Y c₁ F₁ (R Y g c₁ hc₁ F₁ z)) →
      ∃ r : Path.Homotopic.Quotient (a d c₀ hc₀) t',
        (gaussianOddCoefficientStalkIso Y hdg t).hom
          (T.along r ((ST (a d c₀ hc₀)).map (gaussianCompactFourToOdd Y d)
            (toFourthStalk (f Y d) (a d c₀ hc₀) w))) ∈
        ((ST t).map (gaussianSurfaceOddCoefficient Y g (D.completion.cover hg) B.lift.action)).hom.range := by
  have hSheet := @GaussianSurfaceMultisection.exists_selectedSheet p Y g c₀ F₀ Z D hg c₁ hc₁ z hz
  let x := hSheet.choose
  have hx := hSheet.choose_spec.1
  have hPoint := hSheet.choose_spec.2
  have hTransport := @exists_gaussianNormalizedPointTransport p Y d g c₀ F₀ Z D
    (gaussianSurfacePathTotalPaths Y d) (gaussianSurfacePathTotalContractible Y d) (gaussianSurfacePathTotalMetrizable Y d)
    (J Y d) τ hτ classicalProjectiveHilbertDimension hW hSmooth hInt hCompact hProducts hAnchor
    hdg c₁ hc₀ hc₁ F₁ x hPoint w hw
  let r := hTransport.choose
  have hClass := hTransport.choose_spec
  intro h t t' e₀ ed eg he₀ hed heg
  let w₄ := toFourthStalk (f Y d) (a d c₀ hc₀) w
  have hRead := gaussianOddHilbertTransport Y hdg c₁ h hc₁ F₁ e₀ ed eg he₀ hed heg hCompact hMarked τ T hτ hT r w₄
  let v := (gaussianOddCoefficientStalkIso Y hdg t).hom
    (T.along r ((ST (a d c₀ hc₀)).map (gaussianCompactFourToOdd Y d) w₄))
  exact ⟨r,GaussianHilbertRealizedSurface.sheet_mem_odd_range Y hg D B c₁ hc₁ F₁ z hz x hx hPoint eg heg v
    (hRead.trans (congrArg (gaussianActualFibreOddRestriction Y c₁ F₁) hClass))⟩

#print axioms exists_gaussianSurfacePathCoefficient

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
