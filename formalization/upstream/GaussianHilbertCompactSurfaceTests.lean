import MumfordUpstream.GaussianHilbertFibreSupport
import MumfordUpstream.CompactCycleSpecializedPoint
import MumfordUpstream.GaussianHilbertDimensionBounds
import MumfordUpstream.CurveProjectiveHilbertDimensionProof
import MumfordUpstream.GaussianHilbertSheetFibreMap
import MumfordUpstream.CurveHilbertFibreClass

/-! Compact threefold tests cover every generic surface support on each
selected sheet of an actual Gaussian Hilbert multisection. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open Mumford.Betti Mumford.Cubic
open Mumford.GeometricCorrespondences (nativeProduct nativeProductSnd)
open MumfordUpstream.CurveProjectiveHilbertFamilies MumfordUpstream.CurveSmoothRelativeProductModel
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.CurveFlatFamilyFundamentalCycle MumfordUpstream.ProjectiveSchemeCycleComparison
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Graded.GlobalSpecialization.BundleCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Divisors.LineBundles.Open.GradedOverRestriction.BundleCycles
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.CycleResolution.CM.Abelian

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3800000

private abbrev V (g : ℂ[X]) : (Spec (.of ℂ[X])).Opens := PrimeSpectrum.basicOpen g
private abbrev S (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange
private abbrev U {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X]) :=
  Y.parameter.left ⁻¹ᵁ S g

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {P : Polynomial ℚ}
  (H : ProjectiveHilbertFamily (gaussianFiniteFamilyProjectivePresentation Y) P) (G : H.Components)
  (R : IrreducibleCloseds (reducedSupportScheme (H.componentSupport G))) (g : ℂ[X])

private abbrev ν := hilbertMultisectionMap H G R (V g)
private abbrev k := hilbertCoverBaseInclusion (V g)
private abbrev T := hilbertMultisectionSource H G R (V g)
variable (D : CompletedHilbertMultisection (ν Y H G R g) (k g) g)
private abbrev X := relativeProductOpen D.parameter Y.parameter (U Y g)
private abbrev I := hilbertRelativeIdeal Y H G R g D

private abbrev v (c : ℂ) (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ S g)
    (M : GaussianSmoothFibre Y c) (t : schemeComplexPoints (T Y H G R g))
    (ht : schemeComplexPoints.map D.parameter (schemeComplexPoints.map D.immersion t) = finiteParameterPoint c) :=
  gaussianRelativeProductSheet Y g c hc M D.parameter (schemeComplexPoints.map D.immersion t) ht

private abbrev J (c : ℂ) (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ S g)
    (M : GaussianSmoothFibre Y c) (t : schemeComplexPoints (T Y H G R g))
    (ht : schemeComplexPoints.map D.parameter (schemeComplexPoints.map D.immersion t) = finiteParameterPoint c) :=
  (I Y H G R g D).comap (v Y H G R g D c hc M t ht).left

private theorem noetherianClosed {W : Scheme.{0}} [IsNoetherian W] (L : W.IdealSheafData) :
    IsNoetherian L.subscheme := by
  let : IsLocallyNoetherian L.subscheme := LocallyOfFiniteType.isLocallyNoetherian L.subschemeι
  let : CompactSpace L.subscheme := QuasiCompact.compactSpace_of_compactSpace L.subschemeι
  exact ⟨⟩

local instance hilbertTestFibreNoetherian (c : ℂ)
    (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ S g)
    (M : GaussianSmoothFibre Y c) (t : schemeComplexPoints (T Y H G R g))
    (ht : schemeComplexPoints.map D.parameter (schemeComplexPoints.map D.immersion t) = finiteParameterPoint c) :
    IsNoetherian (J Y H G R g D c hc M t ht).subscheme := by
  let : IsNoetherian M.F.toOver.left := M.F.presentation.projective.isNoetherian
  exact noetherianClosed _

/-- The same finitely many compact tests cover the generic surface
support points on every smooth Hilbert sheet of this multisection. -/
theorem exists_gaussianHilbertCompactSurfaceTests
    [Smooth (Y.parameter.left ∣_ S g)] [GaussianIntegralPrincipalFibres Y g]
    (resolve : ResolutionInput) (hW : Y.W.complexDimension = 5) :
    ∃ (ι : Type) (_ : Fintype ι) (M : ι → Variety) (b : ∀ i, (M i).toOver ⟶ Y.W.toOver),
      (∀ i, (M i).complexDimension = 3) ∧
      ∀ (c : ℂ) (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ S g)
        (F : GaussianSmoothFibre Y c) (t : schemeComplexPoints (T Y H G R g))
        (ht : schemeComplexPoints.map D.parameter (schemeComplexPoints.map D.immersion t) = finiteParameterPoint c)
        (_ : ∀ K : irreducibleComponents (J Y H G R g D c hc F t ht).subscheme,
          Foundations.Scheme.SupportDimension.supportTranscendenceDimension (irreducibleSetEquivPoints.symm
            (componentPoint F.F.toOver (J Y H G R g D c hc F t ht) K)) F.F.toOver.hom ≤ 2)
        (z : SchemeDimensionCyclePoint F.F.toOver.hom 2),
        z ∈ (subschemeCycle F.F.toOver (J Y H G R g D c hc F t ht) 2).support →
          ∃ i, (F.iso.hom ≫ CategoryTheory.Limits.pullback.fst Y.parameter.left
            (finiteParameterPoint c).left) z.val ∈ Set.range (b i).left := by
  let hSm : Smooth (Y.parameter.left ∣_ S g) := inferInstance
  let : IsFinite D.parameter.left := D.finite
  let : Etale (D.parameter.left ∣_ S g) := D.etale
  let : Nonempty (D.parameter.left ⁻¹ᵁ S g) := D.nonempty
  let : IsSeparated (compactPeriodParameterLine.hom) :=
    inferInstanceAs (IsSeparated (OAI.PiExponent.ProjectiveLine.structureMap ℂ))
  obtain ⟨_,_,hXSm,hXInt⟩ := relativeProductOpen_geometry D.parameter Y.parameter (S g)
  let : Smooth (X Y H G R g D).hom := hXSm
  let : IsIntegral (X Y H G R g D).left := hXInt
  obtain ⟨A,a,j,ha,hj,hA,w,_,_,hComp,_,_,hw⟩ :=
    exists_gaussianHilbertSurfaceCorrespondence_preservingProjections Y H G R g D hW
  let _ : IsNoetherian A.toOver.left := A.presentation.projective.isNoetherian
  let _ : IsOpenImmersion j.left := hj
  let _ : IsLocallyNoetherian (X Y H G R g D).left := LocallyOfFiniteType.isLocallyNoetherian j.left
  let _ : CompactSpace (X Y H G R g D).left := QuasiCompact.compactSpace_of_compactSpace j.left
  let _ : IsNoetherian (X Y H G R g D).left := ⟨⟩
  let d := hA.symm.trans A.complexDimension_eq_transcendenceDimension
  obtain ⟨L,u,hL,_,hSupports⟩ := exists_resolvedSurfaceSupports_cover_specializations resolve A hA j d w
  let π := a ≫ nativeProductSnd D.E Y.W
  refine ⟨w.support,inferInstance,L,fun i => u i ≫ π,hL,?_⟩
  intro c hc F t ht hDim z hz
  obtain ⟨x,hx,hxz⟩ := gaussianHilbertFibre_support_specializes Y H G R g D c hc F t ht hSm hDim z hz
  have hIn : x ∈ (openOverGradedRestriction j 3 (projectiveToSchemeSurfaceCycle A 3 d w)).support := hw.symm ▸ hx
  let v₀ := v Y H G R g D c hc F t ht
  obtain ⟨i,y,hy⟩ := hSupports x hIn (v₀.left z.val) hxz
  have hProj : (v₀ ≫ j ≫ π).left = F.iso.hom ≫ CategoryTheory.Limits.pullback.fst
      Y.parameter.left (finiteParameterPoint c).left := by
    have h := congrArg Over.Hom.left (gaussianRelativeProductSheet_snd Y g c hc F
      D.parameter (schemeComplexPoints.map D.immersion t) ht)
    rw [show j ≫ π = (j ≫ a) ≫ nativeProductSnd D.E Y.W from (Category.assoc _ _ _).symm,
      hComp, Category.assoc, relativeInclusion_snd]
    exact h
  have hQ : (F.iso.hom ≫ CategoryTheory.Limits.pullback.fst Y.parameter.left
      (finiteParameterPoint c).left) z.val ∈ Set.range (u i ≫ π).left := by
    refine ⟨y,?_⟩
    change π.left ((u i).left y) = _
    rw [hy]
    exact congrArg (fun q => q z.val) hProj
  exact ⟨i,hQ⟩

#print axioms exists_gaussianHilbertCompactSurfaceTests

section ActualMultisection

variable {Y} {g} {c₀ : ℂ} {F₀ : GaussianSmoothFibre Y c₀}
  {Z₀ : DimensionCycleSupport F₀.F 2} (M : GaussianSurfaceMultisection Y F₀ g Z₀)
  (c : ℂ) (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ S g)
  (F : GaussianSmoothFibre Y c)
  (t : schemeComplexPoints (T Y M.hilbertFamily M.component M.multisection g))
  (ht : schemeComplexPoints.map M.completion.parameter (schemeComplexPoints.map M.completion.immersion t) =
    finiteParameterPoint c)

/-- The literal dimension-two cycle on a chosen sheet, before taking
its degree-four class. -/
def gaussianHilbertTestSheetCycle : SchemeDimensionCyclePoint F.F.toOver.hom 2 →₀ ℚ :=
  subschemeCycle F.F.toOver (J Y M.hilbertFamily M.component M.multisection g M.completion c hc F t ht) 2

/-- The cycle used in the compact support tests is the exact original
Hilbert scheme fibre, with the same multiplicities. -/
theorem gaussianHilbertTestSheetCycle_class :
    let d := F.dimension.symm.trans F.F.complexDimension_eq_transcendenceDimension
    GradedAbsoluteClass.BundleCycles.schemeGradedAbsoluteCycleClass F.F.toOver 2 2 d
      (gaussianHilbertTestSheetCycle M c hc F t ht) =
    hilbertFibreSurfaceClass (gaussianFiniteFamilyPoint c) F.hilbertFibreIso F.dimension
      (Hilbert.Functor.pullbackFamily _
        (gaussianHilbertSheetFibreMap M.hilbertFamily M.component M.multisection g M.completion c t ht)
        M.hilbertFamily.universal) := by
  let a := gaussianHilbertSheetFibreMap M.hilbertFamily M.component M.multisection g M.completion c t ht
  have h := gaussianHilbertRelativeSheet_ideal Y M.hilbertFamily M.component M.multisection
    g M.completion c hc F t ht a rfl
  let _ : IsNoetherian F.F.toOver.left := F.F.presentation.projective.isNoetherian
  let I := J Y M.hilbertFamily M.component M.multisection g M.completion c hc F t ht
  let K := (Hilbert.Functor.pullbackFamily (gaussianFiniteFamily Y) a M.hilbertFamily.universal).val.comap
    F.hilbertFibreIso.hom
  let _ : IsNoetherian K.subscheme := noetherianClosed K
  have h' : subschemeCycle F.F.toOver I 2 = subschemeCycle F.F.toOver K 2 := by congr 1
  unfold gaussianHilbertTestSheetCycle hilbertFibreSurfaceClass
  exact congrArg (GradedAbsoluteClass.BundleCycles.schemeGradedAbsoluteCycleClass F.F.toOver 2 2
    (F.dimension.symm.trans F.F.complexDimension_eq_transcendenceDimension)) h'

private abbrev sheetIdeal :=
  J Y M.hilbertFamily M.component M.multisection g M.completion c hc F t ht

/-- Every component on the chosen sheet has dimension at most two,
as follows from the Hilbert polynomial of the original anchor. -/
theorem gaussianHilbertTestSheet_componentDimensionLE
    (C : irreducibleComponents (sheetIdeal M c hc F t ht).subscheme) :
    Foundations.Scheme.SupportDimension.supportTranscendenceDimension
      (irreducibleSetEquivPoints.symm (componentPoint F.F.toOver (sheetIdeal M c hc F t ht) C))
      F.F.toOver.hom ≤ 2 := by
  let a := gaussianHilbertSheetFibreMap M.hilbertFamily M.component M.multisection g M.completion c t ht
  have hIdeal := gaussianHilbertRelativeSheet_ideal Y M.hilbertFamily M.component M.multisection
    g M.completion c hc F t ht a rfl
  exact gaussianHilbertRelativeSheet_componentDimensionLE Y M c F a classicalProjectiveHilbertDimension
    (v Y M.hilbertFamily M.component M.multisection g M.completion c hc F t ht) hIdeal C

#print axioms gaussianHilbertTestSheetCycle_class
#print axioms gaussianHilbertTestSheet_componentDimensionLE

end ActualMultisection

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
