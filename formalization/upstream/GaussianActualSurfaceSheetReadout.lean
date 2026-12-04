import MumfordUpstream.GaussianCompactHilbertAction
import MumfordUpstream.GaussianCompactSurfaceCoefficientComparison
import MumfordUpstream.GaussianHilbertRelativeFibreClass
import MumfordUpstream.GaussianHilbertDimensionBounds
import MumfordUpstream.GaussianHilbertSheetFibreMap
import MumfordUpstream.FlatHilbertSurfaceTransport

/-! On every sheet, the actual compact surface action reads out the
native fibre cycle class of the original Hilbert family. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Polynomial
open Mumford.Betti Mumford.Cubic Mumford.CurveDerivedPushforward Mumford.DeligneIntersectionComplex
open Mumford.FiberBettiStalk Mumford.FiniteDirectImage
open Mumford.GeometricCorrespondences (nativeProduct nativeProductFst nativeProductSnd)
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.CurveSmoothRelativeProductModel MumfordUpstream.CurveFiniteSurfaceLeray
open MumfordUpstream.FlatSurfaceCycleSpecialization
open MumfordUpstream.ProjectiveSchemeCycleComparison MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Divisors.LineBundles.Open.GradedOverRestriction.BundleCycles
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 1500000

private abbrev S (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange
private abbrev A {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X]) :=
  Y.parameter.left ⁻¹ᵁ S g
private abbrev W {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) :=
  schemeComplexPointsFunctor.obj Y.W.toOver
private abbrev ST {S : TopCat.{0}} (t : S) := rationalStalkFunctor t

set_option backward.isDefEq.respectTransparency false in
private theorem integralCompactOpen (R : Variety) (U : R.toOver.left.Opens) (hU : Nonempty U) :
    IsIntegral (openSchemeOver R.toOver U).left := by
  letI : IsIntegral R.toOver.left := R.property
  letI : Nonempty U.toScheme := hU
  exact isIntegral_of_isOpenImmersion U.ι

set_option backward.isDefEq.respectTransparency false in
private theorem smoothCompactOpen (R : Variety) (U : R.toOver.left.Opens) :
    Smooth (openSchemeOver R.toOver U).hom := by
  letI : Smooth R.toOver.hom := R.presentation.smooth
  exact inferInstanceAs (Smooth (U.ι ≫ R.toOver.hom))

private theorem metrizableAnalyticSpace (R : Variety) : MetrizableSpace R.analyticSpace :=
  inferInstance

set_option backward.isDefEq.respectTransparency false in
private theorem relativeOpenGeometry (R M : Variety) {U : Over ProjectiveSpace.complexBase}
    (j : U ⟶ R.toOver) (hj : IsOpenImmersion j.left) (v : M.toOver ⟶ U) :
    IsIntegral U.left ∧ Smooth U.hom ∧ IsNoetherian U.left ∧ MetrizableSpace (schemeComplexPoints U) := by
  letI : IsOpenImmersion j.left := hj
  letI : IsIntegral M.toOver.left := M.property
  letI : IsIntegral R.toOver.left := R.property
  letI : Smooth R.toOver.hom := R.presentation.smooth
  letI : IsNoetherian R.toOver.left := R.presentation.projective.isNoetherian
  letI : T2Space (schemeComplexPoints R.toOver) := inferInstanceAs (T2Space R.analyticSpace)
  letI : MetrizableSpace (schemeComplexPoints R.toOver) := metrizableAnalyticSpace R
  letI : Nonempty U.left := ⟨v.left (Nonempty.some (inferInstanceAs (Nonempty M.toOver.left)))⟩
  letI : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian j.left
  letI : CompactSpace U.left := QuasiCompact.compactSpace_of_compactSpace j.left
  have hSmooth : Smooth U.hom := j.w ▸ inferInstanceAs (Smooth (j.left ≫ R.toOver.hom))
  exact ⟨isIntegral_of_isOpenImmersion j.left, hSmooth, ⟨⟩,
    (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion j).isEmbedding.metrizableSpace⟩

private def coveringCurveInjective (C : TopCat.{0}) : InjectiveResolution (constantRationalSheaf C) :=
  injectiveResolution (constantRationalSheaf C)

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {g : ℂ[X]} (hg : g ≠ 0)
  {c₀ : ℂ} {F₀ : GaussianSmoothFibre Y c₀} {Z₀ : DimensionCycleSupport F₀.F 2}
  (D : GaussianSurfaceMultisection Y F₀ g Z₀)

local instance gaussianActualSheetAmbientPaths : LocallyPathConnectedSpace (W Y) :=
  ChartLocalContractible.locallyPathConnectedSpace_of_chartedSpace Y.W.analyticModel Y.W.analyticSpace
local instance gaussianActualSheetAmbientContractible : StronglyLocallyContractibleSpace (W Y) :=
  ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace Y.W.analyticModel Y.W.analyticSpace
local instance gaussianActualSheetAmbientMetrizable : MetrizableSpace (W Y) :=
  inferInstanceAs (MetrizableSpace Y.W.analyticSpace)

private abbrev C := D.completion.cover hg
private abbrev O := gaussianPrincipalTotalOpen Y g
private abbrev X := gaussianPrincipalTotalSpace Y g
private abbrev f := gaussianPrincipalRestrictedMap Y g
private abbrev s (c : ℂ) (hc) := gaussianAnalyticFibreParameter g c hc
private abbrev T := hilbertMultisectionSource D.hilbertFamily D.component D.multisection (PrimeSpectrum.basicOpen g)
private abbrev ν := @hilbertMultisectionMap (gaussianFiniteFamily Y) D.1
  (gaussianFiniteFamilyProjectivePresentation Y) D.hilbertFamily D.component D.multisection
  (PrimeSpectrum.basicOpen g)
private abbrev Rp := relativeProductOpen D.completion.parameter Y.parameter (A Y g)

local instance gaussianActualSheetHausdorff : T2Space (C Y hg D).openCurve := by
  let : T2Space (C Y hg D).compactCurve := inferInstanceAs (T2Space D.completion.E.analyticSpace)
  exact (C Y hg D).openEmbedding.isEmbedding.t2Space
local instance gaussianActualSheetPaths : LocallyPathConnectedSpace (X Y (g := g)) :=
  (O Y (g := g)).isOpenEmbedding.locallyPathConnectedSpace
local instance gaussianActualSheetContractible : StronglyLocallyContractibleSpace (X Y (g := g)) :=
  (O Y (g := g)).isOpenEmbedding.stronglyLocallyContractibleSpace
local instance gaussianActualSheetMetrizable : MetrizableSpace (X Y (g := g)) :=
  (O Y (g := g)).isOpenEmbedding.isEmbedding.metrizableSpace

private abbrev J := injectiveResolution (constantRationalSheaf (X Y (g := g)))
private abbrev B₄ (c : ℂ) (hc) (F : GaussianSmoothFibre Y c) :=
  flatHilbertFibreReadout (f Y (g := g)) (J Y) (s (g := g) c hc) F.F
    (gaussianSmoothFibreAnalyticComparison Y g c hc F)

private theorem actualRelativeHilbertSheetClass
    [hI : IsIntegral (Rp Y D).left] [hSm : Smooth (Rp Y D).hom]
    [hN : IsNoetherian (Rp Y D).left] [hMet : MetrizableSpace (schemeComplexPoints (Rp Y D))]
    (degree : ClassicalProjectiveHilbertDimension) (total : ClassicalFlatFamilySupportDimension)
    (specialize : ClassicalFlatSurfaceCycleFibre) (hSmooth : Smooth (Y.parameter.left ∣_ S g))
    (c : ℂ) (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ S g)
    (M : GaussianSmoothFibre Y c) (t : schemeComplexPoints (T Y D))
    (h : schemeComplexPoints.map D.completion.parameter (schemeComplexPoints.map D.completion.immersion t) =
      finiteParameterPoint c)
    (v : schemeComplexPoints D.completion.E.toOver)
    (hv : schemeComplexPoints.map D.completion.parameter v = finiteParameterPoint c)
    (ht : v = schemeComplexPoints.map D.completion.immersion t)
    (hn : 3 + 2 = TranscendenceDimension.schemeTranscendenceDimension (Rp Y D).hom) :
    Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) 4
        (gaussianRelativeProductSheet Y g c hc M D.completion.parameter v hv)
        (GradedAbsoluteClass.BundleCycles.schemeGradedAbsoluteCycleClass (Rp Y D) 3 2 hn
          (hilbertSurfaceCycle Y D.hilbertFamily D.component D.multisection g D.completion)) =
      hilbertFibreSurfaceClass (gaussianFiniteFamilyPoint c) M.hilbertFibreIso M.dimension
        (Hilbert.Functor.pullbackFamily _
          (gaussianHilbertSheetFibreMap D.hilbertFamily D.component D.multisection g D.completion c t h)
          D.hilbertFamily.universal) := by
  subst v
  let a := gaussianHilbertSheetFibreMap D.hilbertFamily D.component D.multisection g D.completion c t h
  let j : M.F.toOver ⟶ Rp Y D := gaussianRelativeProductSheet Y g c hc M D.completion.parameter
    (schemeComplexPoints.map D.completion.immersion t) h
  have hIdeal := gaussianHilbertRelativeSheet_ideal Y D.hilbertFamily D.component D.multisection
    g D.completion c hc M t h a rfl
  exact @gaussianHilbertRelativeFibreClass p Y _ D.hilbertFamily D.component D.multisection
    g D.completion hI hSm hN hMet c hc M t h specialize hSmooth hn
    (gaussianHilbertRelative_componentDimensionLE Y D degree total t)
    (gaussianHilbertRelativeSheet_componentDimensionLE Y D c M a degree j hIdeal) a rfl

/-- The cohomological coefficient on a selected sheet is the Betti
class of the original Hilbert fibre, with multiplicity one on the
covering sheet. -/
theorem gaussianActualSurfaceSheetReadout
    (degree : ClassicalProjectiveHilbertDimension) (total : ClassicalFlatFamilySupportDimension)
    (specialize : ClassicalFlatSurfaceCycleFibre)
    (connected : IntegralComplexAnalyticOpenPathConnected)
    (hSmooth : Smooth (Y.parameter.left ∣_ S g))
    (hIntegral : GeometricallyIntegral (Y.parameter.left ∣_ S g))
    (hW : Y.W.complexDimension = 5)
    {R : Variety} (F : R.toOver ⟶ (nativeProduct D.completion.E Y.W).toOver)
    (j : Rp Y D ⟶ R.toOver)
    (hF : IsProper F.left) (hR : R.complexDimension = 5) (w : RationalDimensionCycle R 2)
    (hj : IsOpenImmersion j.left)
    (hComp : j ≫ F = relativeProductOpenInclusion D.completion.parameter Y.parameter (A Y g) ≫
      relativeInclusion D.completion.parameter Y.parameter)
    (hk : (F ≫ nativeProductFst D.completion.E Y.W) ≫ D.completion.parameter =
      (F ≫ nativeProductSnd D.completion.E Y.W) ≫ Y.parameter)
    (hPB : IsPullback (relativeProductOpenSecond D.completion.parameter Y.parameter (A Y g)).left j.left
      (A Y g).ι (F ≫ nativeProductSnd D.completion.E Y.W).left)
    (hRes : ∀ [N : IsNoetherian (Rp Y D).left], @openOverGradedRestriction _ _ N j hj 3
      (projectiveToSchemeSurfaceCycle R 3 (hR.symm.trans R.complexDimension_eq_transcendenceDimension) w) =
      hilbertSurfaceCycle Y D.hilbertFamily D.component D.multisection g D.completion)
    (c : ℂ) (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ S g)
    (M : GaussianSmoothFibre Y c)
    (z : (C Y hg D).openCurve) (hz : (C Y hg D).ν z = s (g := g) c hc)
    (t : schemeComplexPoints (T Y D)) (ht : schemeComplexPoints.map D.completion.immersion t = z.val)
    (h : schemeComplexPoints.map D.completion.parameter (schemeComplexPoints.map D.completion.immersion t) =
      finiteParameterPoint c) :
    ∃ x : (ST (s (g := g) c hc)).obj (C Y hg D).coefficient,
      B₄ Y c hc M ((ST (s (g := g) c hc)).map
        (finiteCoverSurfaceCoefficient (C Y hg D).ν
          (finiteCover_isClosedMap (C Y hg D).covering (C Y hg D).finiteFibres)
          (C Y hg D).finiteFibres
          (gaussianCompactHilbertAction Y g hg D.completion connected hSmooth hIntegral hW F j hF hR w hk hPB).action) x) =
      hilbertFibreSurfaceClass (gaussianFiniteFamilyPoint c) M.hilbertFibreIso M.dimension
        (Hilbert.Functor.pullbackFamily _
          (gaussianHilbertSheetFibreMap D.hilbertFamily D.component D.multisection g D.completion c t h)
          D.hilbertFamily.universal) := by
  let s₀ := s (g := g) c hc
  let Z : CurveCorrespondence D.completion.E Y.W :=
    @relativeSurfaceCorrespondence D.completion.E Y.W R D.completion.dimension hW hR F hF w
  let G : R.toOver ⟶ Y.W.toOver := F ≫ nativeProductSnd D.completion.E Y.W
  let V₀ := G.left ⁻¹ᵁ A Y g
  let V₁ := openSchemeOver R.toOver V₀
  let C₀ := C Y hg D
  let e : fiberSpace C₀.ν s₀ := ⟨z,hz⟩
  let : IsOpenImmersion j.left := hj
  let hNoethR : IsNoetherian R.toOver.left := R.presentation.projective.isNoetherian
  let : IsNoetherian R.toOver.left := hNoethR
  let hMetR := metrizableAnalyticSpace R
  let : IsIntegral R.toOver.left := R.property
  let : Smooth R.toOver.hom := R.presentation.smooth
  have hGeom := gaussianCompactSurfaceGeometry Y g D.completion G j hPB hSmooth hIntegral connected
  let hIntV : IsIntegral V₁.left := integralCompactOpen R V₀ hGeom.1
  let hSmoothV : Smooth V₁.hom := smoothCompactOpen R V₀
  let hNoethV : IsNoetherian V₁.left := gaussianCompactModel_openNoetherian R V₀
  let hMetV : MetrizableSpace (schemeComplexPoints V₁) := gaussianCompactModel_openMetrizable R V₀
  let : LocallyPathConnectedSpace C₀.compactCurve :=
    ChartLocalContractible.locallyPathConnectedSpace_of_chartedSpace
      D.completion.E.analyticModel D.completion.E.analyticSpace
  let : StronglyLocallyContractibleSpace C₀.compactCurve :=
    ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace
      D.completion.E.analyticModel D.completion.E.analyticSpace
  let : MetrizableSpace C₀.compactCurve := metrizableAnalyticSpace D.completion.E
  let hPathC : LocallyPathConnectedSpace C₀.openCurve := C₀.openEmbedding.locallyPathConnectedSpace
  let hContractC : StronglyLocallyContractibleSpace C₀.openCurve :=
    C₀.openEmbedding.stronglyLocallyContractibleSpace
  let hMetC : MetrizableSpace C₀.openCurve := C₀.openEmbedding.isEmbedding.metrizableSpace
  let v : M.F.toOver ⟶ Rp Y D := gaussianRelativeProductSheet Y g c hc M D.completion.parameter
    (schemeComplexPoints.map D.completion.immersion t) h
  have hRp := @relativeOpenGeometry R M.F (Rp Y D) j hj v
  let hIntRp := hRp.1
  let hSmoothRp := hRp.2.1
  let hNoethRp := hRp.2.2.1
  let hMetRp := hRp.2.2.2
  let IC := coveringCurveInjective C₀.openCurve
  let z₀ := hilbertSurfaceCycle Y D.hilbertFamily D.component D.multisection g D.completion
  have coefficientForCover := @exists_gaussianCompactSurfaceCoefficient_readout p Y g hg
    (T Y D) (hilbertCoverBase (PrimeSpectrum.basicOpen g)) (ν Y D)
    (hilbertCoverBaseInclusion (PrimeSpectrum.basicOpen g)) D.completion
  have coefficientForCycle := @coefficientForCover R F hW hR hF w hk j hComp hPB
    hj hNoethR hMetR hIntRp hSmoothRp hNoethRp hMetRp
  have coefficientForProjection := @coefficientForCycle
    hIntV hSmoothV hNoethV hMetV hGeom.1 hGeom.2.1 hGeom.2.2.1 hGeom.2.2.2.some
    (gaussianActualSheetPaths Y (g := g)) (gaussianActualSheetContractible Y (g := g))
    (gaussianActualSheetMetrizable Y (g := g)) hPathC hContractC hMetC
  have coefficientForSheet := coefficientForProjection (J Y (g := g)) IC c hc M e z₀
  have hCoefficient := coefficientForSheet (@hRes hNoethRp)
  rcases hCoefficient with ⟨x,hx⟩
  have hSheet := @actualRelativeHilbertSheetClass p Y g _ _ _ D hIntRp hSmoothRp hNoethRp hMetRp
    degree total specialize hSmooth c hc M t h e.val.val (congrArg Subtype.val e.property) ht.symm
    (GradedOpenClass.BundleCycles.openOverGraded_codimension j 3 2
      (hR.symm.trans R.complexDimension_eq_transcendenceDimension))
  let u := @gaussianCompactSurfaceDerivedAction p Y g hg
    (T Y D) (hilbertCoverBase (PrimeSpectrum.basicOpen g)) (ν Y D)
    (hilbertCoverBaseInclusion (PrimeSpectrum.basicOpen g)) D.completion R Z F hk
    hGeom.1 hGeom.2.1 hGeom.2.2.1 hIntV hSmoothV hNoethV hMetV
    (gaussianActualSheetPaths Y) (gaussianActualSheetContractible Y) (gaussianActualSheetMetrizable Y)
    hPathC hContractC hMetC (J Y) IC hGeom.2.2.2.some 3
    (hR.symm.trans R.complexDimension_eq_transcendenceDimension) w
  have hAction : (gaussianCompactHilbertAction Y g hg D.completion connected hSmooth hIntegral hW
      F j hF hR w hk hPB).action = u := by
    unfold GaussianCompactHilbertAction.action gaussianCompactHilbertAction
    rfl
  let read (u₀ : GaussianSurfaceAction Y g C₀) : M.F.rationalCohomology 4 :=
    B₄ Y c hc M ((ST s₀).map (finiteCoverSurfaceCoefficient C₀.ν
      (finiteCover_isClosedMap C₀.covering C₀.finiteFibres) C₀.finiteFibres u₀) x)
  have hRead : read u = hilbertFibreSurfaceClass (gaussianFiniteFamilyPoint c) M.hilbertFibreIso M.dimension
      (Hilbert.Functor.pullbackFamily _
        (gaussianHilbertSheetFibreMap D.hilbertFamily D.component D.multisection g D.completion c t h)
        D.hilbertFamily.universal) := hx.trans hSheet
  refine ⟨x,?_⟩
  change read (gaussianCompactHilbertAction Y g hg D.completion connected hSmooth hIntegral hW
    F j hF hR w hk hPB).action = _
  exact (congrArg read hAction).trans hRead

#print axioms gaussianActualSurfaceSheetReadout

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
