import MumfordUpstream.FlatSurfaceCycleSpecialization
import MumfordUpstream.GaussianHilbertRelativeAmbient
import MumfordUpstream.GaussianHilbertSurfaceCycle
import MumfordUpstream.CurveHilbertFibreClass

/-! Refined specialization on the actual relative Hilbert family. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Polynomial TopologicalSpace
open Mumford.Cubic Mumford.Betti
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.CurveSmoothRelativeProductModel MumfordUpstream.CurveFlatFamilyFundamentalCycle
open MumfordUpstream.FlatSurfaceCycleSpecialization
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev A := Spec (.of ℂ[X])
private abbrev V (g : ℂ[X]) := PrimeSpectrum.basicOpen g
private abbrev S (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange
private abbrev Q := ModuleCat.of ℚ ℚ

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {P : Polynomial ℚ}
  (H : ProjectiveHilbertFamily (gaussianFiniteFamilyProjectivePresentation Y) P) (G : H.Components)
  (R : IrreducibleCloseds (reducedSupportScheme (H.componentSupport G))) (g : ℂ[X])

private abbrev ν := hilbertMultisectionMap H G R (V g)
private abbrev k := hilbertCoverBaseInclusion (V g)
private abbrev T := hilbertMultisectionSource H G R (V g)
variable (D : CompletedHilbertMultisection (ν Y H G R g) (k g) g)
private abbrev X := relativeProductOpen D.parameter Y.parameter (Y.parameter.left ⁻¹ᵁ S g)
private abbrev I := hilbertRelativeIdeal Y H G R g D

variable [IsIntegral (X Y H G R g D).left] [Smooth (X Y H G R g D).hom]
  [IsNoetherian (X Y H G R g D).left] [MetrizableSpace (schemeComplexPoints (X Y H G R g D))]

private theorem noetherianIdealSubscheme {X : Scheme.{0}} [IsNoetherian X] (I : X.IdealSheafData) :
    IsNoetherian I.subscheme := by
  let : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  let : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace I.subschemeι
  exact ⟨⟩

local instance gaussianFlatSurfaceNoetherian : IsNoetherian (I Y H G R g D).subscheme :=
  noetherianIdealSubscheme _

variable (c : ℂ) (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ S g)
  (M : GaussianSmoothFibre Y c) (t : schemeComplexPoints (T Y H G R g))
  (ht : schemeComplexPoints.map D.parameter (schemeComplexPoints.map D.immersion t) = finiteParameterPoint c)

private abbrev v := gaussianRelativeProductSheet Y g c hc M D.parameter (schemeComplexPoints.map D.immersion t) ht
private abbrev I₀ := (I Y H G R g D).comap (v Y H G R g D c hc M t ht).left
local instance gaussianFlatFibreSurfaceNoetherian : IsNoetherian (I₀ Y H G R g D c hc M t ht).subscheme := by
  let : IsNoetherian M.F.toOver.left := M.F.presentation.projective.isNoetherian
  exact noetherianIdealSubscheme _

/-- The relative scheme cycle restricted to the literal analytic sheet
is the native class of the original Hilbert fibre. -/
theorem gaussianHilbertRelativeFibreClass
    (specialize : ClassicalFlatSurfaceCycleFibre)
    (hs : Smooth (Y.parameter.left ∣_ S g))
    (hn : 3 + 2 = TranscendenceDimension.schemeTranscendenceDimension (X Y H G R g D).hom)
    (hDim : ∀ C : irreducibleComponents (I Y H G R g D).subscheme,
      SupportDimension.supportTranscendenceDimension (irreducibleSetEquivPoints.symm
        (componentPoint (X Y H G R g D) (I Y H G R g D) C)) (X Y H G R g D).hom ≤ 3)
    (hFibreDim : ∀ C : irreducibleComponents (I₀ Y H G R g D c hc M t ht).subscheme,
      SupportDimension.supportTranscendenceDimension (irreducibleSetEquivPoints.symm
        (componentPoint M.F.toOver (I₀ Y H G R g D c hc M t ht) C)) M.F.toOver.hom ≤ 2)
    (a : Over.mk (gaussianFiniteFamilyPoint c) ⟶ H.parameter)
    (ha : a.left = (hilbertMultisectionClassifyingPoint H G R g t).left) :
    Betti.Scheme.schemeBettiMap Q 4 (v Y H G R g D c hc M t ht)
      (GradedAbsoluteClass.BundleCycles.schemeGradedAbsoluteCycleClass (X Y H G R g D) 3 2 hn
        (hilbertSurfaceCycle Y H G R g D)) =
      hilbertFibreSurfaceClass (gaussianFiniteFamilyPoint c) M.hilbertFibreIso M.dimension
        (Hilbert.Functor.pullbackFamily (gaussianFiniteFamily Y) a H.universal) := by
  let X₀ := X Y H G R g D
  let v₀ := v Y H G R g D c hc M t ht
  let I' := I Y H G R g D
  let a₀ := hilbertRelativeAmbientOverProjection Y H G R g D
  let : Nonempty (T Y H G R g).left := ⟨t.left (⊥ : PrimeSpectrum ℂ)⟩
  let : IsOpenImmersion D.immersion.left := D.openImmersion
  let : IsIntegral (T Y H G R g).left := isIntegral_of_isOpenImmersion D.immersion.left
  let : Smooth (T Y H G R g).hom := hilbertRelativeBase_smooth Y H G R g D
  let : IsNoetherian D.E.toOver.left := D.E.presentation.projective.isNoetherian
  let : IsLocallyNoetherian (T Y H G R g).left := LocallyOfFiniteType.isLocallyNoetherian D.immersion.left
  let : CompactSpace (T Y H G R g).left := QuasiCompact.compactSpace_of_compactSpace D.immersion.left
  let : IsNoetherian (T Y H G R g).left := ⟨⟩
  let : IsIntegral M.F.toOver.left := M.F.property
  let : IsNoetherian M.F.toOver.left := M.F.presentation.projective.isNoetherian
  let dimF : 2 + 2 = TranscendenceDimension.schemeTranscendenceDimension M.F.toOver.hom :=
    M.dimension.symm.trans M.F.complexDimension_eq_transcendenceDimension
  obtain ⟨hFlat,hProp,_⟩ := hilbertRelativeFamily_geometry Y H G R g D
  have h := specialize a₀ (hilbertRelativeBase_dimension Y H G R g D)
    (hilbertRelativeAmbientOverProjection_smooth Y H G R g D hs)
    (hilbertRelativeAmbientOverProjection_isProper Y H G R g D) I' hFlat hProp t M.F v₀
    ((gaussianHilbertRelativeSheet_isPullback Y H G R g D c hc M t ht).flip) hn dimF hDim hFibreDim
  let J := (Hilbert.Functor.pullbackFamily (gaussianFiniteFamily Y) a H.universal).val.comap M.hilbertFibreIso.hom
  have hI : I'.comap v₀.left = J := gaussianHilbertRelativeSheet_ideal Y H G R g D c hc M t ht a ha
  let : IsNoetherian J.subscheme := noetherianIdealSubscheme _
  have hJ :
      subschemeCycle M.F.toOver (I'.comap v₀.left) 2 = subschemeCycle M.F.toOver J 2 := by
    congr 1
  rw [hJ] at h
  exact h

#print axioms gaussianHilbertRelativeFibreClass

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
