import MumfordUpstream.GaussianOddCoefficientFibre
import MumfordUpstream.GaussianOddCoefficientOpenRestriction
import MumfordUpstream.GaussianCofiniteTateFibres
import MumfordUpstream.GaussianAlgebraicFibreOpenCompatibility
import MumfordUpstream.RationalCartesianFibreBetti

/-! The odd coefficient on a fixed Gaussian fibre is independent of the
principal neighbourhood chosen for its stalk comparison. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology TopCat.Presheaf
open AlgebraicGeometry Polynomial
open Mumford.Cubic Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.FiberBettiStalk Mumford.CurveFiberStalk Mumford.CurveDerivedStalk
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.CurveMarkedOpenLeray MumfordUpstream.RationalHigherDirectImageCartesian
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
local instance gaussianFibreOpenDerived (S : TopCat.{0}) :
    HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {d g : ℂ[X]} (h : d ∣ g)
  (c : ℂ)
  (hd : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ (gaussianPrincipalParameterOpen d).opensRange)
  (hg : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ (gaussianPrincipalParameterOpen g).opensRange)
  (M : GaussianSmoothFibre Y c)

private abbrev X (u : ℂ[X]) := gaussianPrincipalTotalSpace Y u
private abbrev U (u : ℂ[X]) := (Opens.toTopCat (X Y u)).obj (gaussianPrincipalMarkedOpen Y u)
private abbrev f (u : ℂ[X]) := gaussianPrincipalRestrictedMap Y u
private abbrev W := schemeComplexPointsFunctor.obj Y.W.toOver
private abbrev embedX (u : ℂ[X]) := (gaussianPrincipalTotalOpen Y u).isOpenEmbedding
private abbrev xd := gaussianAnalyticFibreParameter d c hd
private abbrev xg := gaussianAnalyticFibreParameter g c hg
private abbrev J (u : ℂ[X]) := injectiveResolution (constantRationalSheaf (X Y u))
private abbrev a := gaussianPrincipalTotalInclusionOfDvd Y h
private abbrev cf := gaussianPrincipalTotalInclusionOfDvd_square Y h

local instance gaussianFibreOpenAmbientLocalContractibility : StronglyLocallyContractibleSpace (W Y) :=
  ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace Y.W.analyticModel Y.W.analyticSpace

local instance gaussianFibreOpenAmbientMetrizable : MetrizableSpace (W Y) :=
  inferInstanceAs (MetrizableSpace Y.W.analyticSpace)

local instance gaussianFibreOpenCompactLocalContractibility (u : ℂ[X]) :
    StronglyLocallyContractibleSpace (X Y u) := (embedX Y u).stronglyLocallyContractibleSpace

local instance gaussianFibreOpenCompactMetrizable (u : ℂ[X]) :
    MetrizableSpace (X Y u) := (embedX Y u).isEmbedding.metrizableSpace

private abbrev β (u : ℂ[X])
    (hu : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ (gaussianPrincipalParameterOpen u).opensRange) :
    TopCat.of M.F.analyticSpace ≅ fiberSpace (f Y u) (gaussianAnalyticFibreParameter u c hu) :=
  TopCat.isoOfHomeo (gaussianSmoothFibreAnalyticComparison Y u c hu M)

private abbrev compactFourReadout (u : ℂ[X])
    (hu : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ (gaussianPrincipalParameterOpen u).opensRange) :
    directImageStalk (f Y u) 4 (gaussianAnalyticFibreParameter u c hu) ⟶
      Basic.singularCohomology Q (TopCat.of M.F.analyticSpace) 4 :=
  derivedStalkToFiberBetti (f Y u) (J Y u) 4 (gaussianAnalyticFibreParameter u c hu) ≫
    Functor.singularCohomologyPullback Q (β Y c M u hu).hom 4

theorem gaussianCompactFourStalkIso_readout :
    (gaussianCompactFourStalkIso Y h (xg c hg)).hom ≫ compactFourReadout Y c M g hg =
      compactFourReadout Y c M d hd := by
  let hb := gaussianPrincipalParameterInclusionOfDvd_isOpenEmbedding h
  let ha := (gaussianPrincipalTotalInclusionOfDvd_isOpenEmbedding Y h).isEmbedding
  let hr := gaussianPrincipalTotalInclusionOfDvd_range Y h
  let e := higherDirectImageCartesianStalkIso (a Y h) hb (cf Y h) ha hr (J Y d) (J Y g) 4 (xg c hg)
  have hβ : (β Y c M g hg).hom ≫ cartesianFibreMap (a Y h) (cf Y h) (xg c hg) =
    (β Y c M d hd).hom := gaussianFibreComparison_open Y h c hd hg M
  change e.hom ≫ derivedStalkToFiberBetti (f Y g) (J Y g) 4 (xg c hg) ≫
      Functor.singularCohomologyPullback Q (β Y c M g hg).hom 4 =
    derivedStalkToFiberBetti (f Y d) (J Y d) 4 (xd c hd) ≫
      Functor.singularCohomologyPullback Q (β Y c M d hd).hom 4
  rw [reassoc_of% (higherDirectImageCartesianStalkIso_fibre (a Y h) hb (cf Y h) ha hr
    (J Y d) (J Y g) 4 (xg c hg)), ← Functor.singularCohomologyPullback_comp,
    hβ]
  rfl

private abbrev St {S : TopCat.{0}} (x : S) := TopCat.Sheaf.forget R S ⋙ stalkFunctor R x
private abbrev coeffQuotient (u : ℂ[X]) :=
  sourceRestrictionImageQuotient (gaussianPrincipalMarkedInclusion Y u) (f Y u)
    (𝟙 _ - sourceOverEndomorphism (f Y u) (gaussianPrincipalRestrictedSign Y u)
      (gaussianPrincipalRestrictedSign_over Y u))

/-- Both normalized odd stalk readouts agree on the same algebraic
Gaussian fibre after restriction to a smaller principal open. -/
theorem gaussianOddCoefficientStalkIso_readout
    (ed : (St (xd c hd)).obj (gaussianOddCoefficientImage Y d) ≃ₗ[ℚ] gaussianActualFibreOddSpace Y c M)
    (eg : (St (xg c hg)).obj (gaussianOddCoefficientImage Y g) ≃ₗ[ℚ] gaussianActualFibreOddSpace Y c M)
    (hEd : ∀ z, ed ((St (xd c hd)).map (coeffQuotient Y d) z) =
      gaussianActualFibreOddRestriction Y c M (compactFourReadout Y c M d hd z))
    (hEg : ∀ z, eg ((St (xg c hg)).map (coeffQuotient Y g) z) =
      gaussianActualFibreOddRestriction Y c M (compactFourReadout Y c M g hg z))
    (u : (St (xd c hd)).obj (gaussianOddCoefficientImage Y d)) :
    eg ((gaussianOddCoefficientStalkIso Y h (xg c hg)).hom u) = ed u := by
  let A := St (xd c hd)
  let q := coeffQuotient Y d
  let : Epi q := by
    change Epi (factorThruImage _)
    infer_instance
  let : A.IsLeftAdjoint := by
    classical
    exact (stalkSkyscraperSheafAdjunction (C := R) (xd c hd)).isLeftAdjoint
  have : Epi (A.map q) := inferInstance
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective (A.map q)).mp inferInstance u
  have hq := ConcreteCategory.congr_hom (gaussianOddCoefficientStalkIso_factor Y h (xg c hg)) z
  change (gaussianOddCoefficientStalkIso Y h (xg c hg)).hom (A.map q z) =
    (St (xg c hg)).map (coeffQuotient Y g) ((gaussianCompactFourStalkIso Y h (xg c hg)).hom z) at hq
  have hF := ConcreteCategory.congr_hom (gaussianCompactFourStalkIso_readout Y h c hd hg M) z
  change compactFourReadout Y c M g hg ((gaussianCompactFourStalkIso Y h (xg c hg)).hom z) =
    compactFourReadout Y c M d hd z at hF
  calc
    _ = eg ((St (xg c hg)).map (coeffQuotient Y g)
      ((gaussianCompactFourStalkIso Y h (xg c hg)).hom z)) := congrArg eg hq
    _ = gaussianActualFibreOddRestriction Y c M
      (compactFourReadout Y c M g hg ((gaussianCompactFourStalkIso Y h (xg c hg)).hom z)) := hEg _
    _ = gaussianActualFibreOddRestriction Y c M (compactFourReadout Y c M d hd z) :=
      congrArg (gaussianActualFibreOddRestriction Y c M) hF
    _ = _ := (hEd z).symm

section ProductCharts

private abbrev embedU (u : ℂ[X]) :=
  (embedX Y u).comp (gaussianPrincipalMarkedOpen Y u).isOpenEmbedding

local instance gaussianFibreOpenMarkedLocalContractibility (u : ℂ[X]) :
    StronglyLocallyContractibleSpace (U Y u) := (embedU Y u).stronglyLocallyContractibleSpace

local instance gaussianFibreOpenMarkedMetrizable (u : ℂ[X]) :
    MetrizableSpace (U Y u) := (embedU Y u).isEmbedding.metrizableSpace

local instance gaussianFibreOpenMarkedLocallyPathConnected (u : ℂ[X]) :
    LocallyPathConnectedSpace (U Y u) := by
  let : StronglyLocallyContractibleSpace (U Y u) := gaussianFibreOpenMarkedLocalContractibility Y u
  infer_instance

private abbrev I (u : ℂ[X]) := injectiveResolution (constantRationalSheaf (U Y u))
private abbrev mark (u : ℂ[X]) := gaussianPrincipalMarkedInclusion Y u ≫ f Y u

/-- The normalized equivalences from the two product-chart computations
identify the same odd quotient of the fixed Gaussian fibre. -/
theorem exists_gaussianOddCoefficientFibreEquiv_open
    (hdX : ContractibleProductChartBasis (f Y d)) (hdU : ContractibleProductChartBasis (mark Y d))
    (hgX : ContractibleProductChartBasis (f Y g)) (hgU : ContractibleProductChartBasis (mark Y g)) :
    ∃ (ed : (St (xd c hd)).obj (gaussianOddCoefficientImage Y d) ≃ₗ[ℚ] gaussianActualFibreOddSpace Y c M)
      (eg : (St (xg c hg)).obj (gaussianOddCoefficientImage Y g) ≃ₗ[ℚ] gaussianActualFibreOddSpace Y c M),
        (∀ z, ed ((St (xd c hd)).map (coeffQuotient Y d) z) =
          gaussianActualFibreOddRestriction Y c M (compactFourReadout Y c M d hd z)) ∧
        (∀ z, eg ((St (xg c hg)).map (coeffQuotient Y g) z) =
          gaussianActualFibreOddRestriction Y c M (compactFourReadout Y c M g hg z)) ∧
        ∀ u, eg ((gaussianOddCoefficientStalkIso Y h (xg c hg)).hom u) = ed u := by
  obtain ⟨ed₀,ed,hd₀,hdq⟩ :=
    exists_gaussianOddCoefficientFibreEquiv Y d c hd M (J Y d) (I Y d) hdX hdU
  obtain ⟨eg₀,eg,hg₀,hgq⟩ :=
    exists_gaussianOddCoefficientFibreEquiv Y g c hg M (J Y g) (I Y g) hgX hgU
  have hEd : ∀ z, ed ((St (xd c hd)).map (coeffQuotient Y d) z) =
        gaussianActualFibreOddRestriction Y c M (compactFourReadout Y c M d hd z) :=
    fun z => (hdq z).trans (congrArg (gaussianActualFibreOddRestriction Y c M) (hd₀ z))
  have hEg : ∀ z, eg ((St (xg c hg)).map (coeffQuotient Y g) z) =
        gaussianActualFibreOddRestriction Y c M (compactFourReadout Y c M g hg z) :=
    fun z => (hgq z).trans (congrArg (gaussianActualFibreOddRestriction Y c M) (hg₀ z))
  exact ⟨ed,eg,hEd,hEg,gaussianOddCoefficientStalkIso_readout Y h c hd hg M ed eg hEd hEg⟩

end ProductCharts

#print axioms gaussianCompactFourStalkIso_readout
#print axioms gaussianOddCoefficientStalkIso_readout
#print axioms exists_gaussianOddCoefficientFibreEquiv_open

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
