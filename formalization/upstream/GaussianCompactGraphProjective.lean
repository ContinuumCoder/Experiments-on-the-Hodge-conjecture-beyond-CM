import MumfordUpstream.GaussianCompactGraph
import MumfordUpstream.CyclicPeriodProjectivePoints
import OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed
import OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.ClosedTensorDomain
import OAI.AlgebraicGeometry.Resolution.Blowups.Integral.SchemeImage

/-! The original compact Gaussian graph is integral and projective, and
its marked affine open lies in the smooth locus. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open Mumford.Cubic Mumford.CyclicPeriodField MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry OAI.PiExponent
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula
open scoped MonoidalCategory TensorProduct

noncomputable section

set_option backward.defeqAttrib.useBackward false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 4000

private abbrev CS := Over Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Presentation (X : CS) := Foundations.Scheme.SmoothProjective.ProjectivePresentation X.left X.hom

def productTensorIso (X Y : CS) : X ⨯ Y ≅ X ⊗ Y := by
  let e := Over.prodLeftIsoPullback X Y
  refine Over.isoMk e ?_
  rw [← (prod.fst (X := X) (Y := Y)).w]
  change e.hom ≫ pullback.fst X.hom Y.hom ≫ X.hom = (prod.fst (X := X) (Y := Y)).left ≫ X.hom
  rw [Over.prodLeftIsoPullback_hom_fst_assoc]

def productPresentation (X Y : CS) (P : Presentation X) (Q : Presentation Y) :
    Presentation (X ⨯ Y) where
  ambientDimension := (Albanese.Construction.SegreClosed.tensorProjectivePresentation X Y P Q).ambientDimension
  embedding := (productTensorIso X Y).hom.left ≫
    (Albanese.Construction.SegreClosed.tensorProjectivePresentation X Y P Q).embedding
  closedImmersion := by
    let T := Albanese.Construction.SegreClosed.tensorProjectivePresentation X Y P Q
    let : IsClosedImmersion T.embedding := T.closedImmersion
    change IsClosedImmersion ((productTensorIso X Y).hom.left ≫ T.embedding)
    infer_instance
  over_base := by
    let T := Albanese.Construction.SegreClosed.tensorProjectivePresentation X Y P Q
    change ((productTensorIso X Y).hom.left ≫ T.embedding) ≫ _ = _
    rw [Category.assoc, T.over_base, (productTensorIso X Y).hom.w]

theorem parameterLine_projective : Nonempty (Presentation compactPeriodParameterLine) := by
  let P := compactPeriodParameterLine
  let : IsProper P.hom := ProjectiveLine.structureMap_isProper ℂ
  let : Nonempty P.left := ⟨(ProjectiveLine.chartMap ℂ false) ⟨⊥, Ideal.isPrime_bot⟩⟩
  let H := ProjectiveO1.lineBundle (R := ℂ) (σ := Bool)
  have hH : H.IsAmple := ProjectiveO1.lineBundle_ample
  obtain ⟨n, j, hj, hj_base⟩ := NumericalAmpleness.ample_finite_projective_embedding P.hom H hH
  exact ⟨⟨n, j, hj, hj_base⟩⟩

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev A := gaussianCompactProductScheme p hp
private abbrev U := affineSchemeOver ℂ (OrderedAffineRing p)

theorem gaussianCompactProduct_projective : Nonempty (Presentation (A p hp)) := by
  obtain ⟨C⟩ := compactPeriodProjectivePresentation_nonempty .gaussian p hp
  obtain ⟨E⟩ := compactCurve_projectivePresentation_nonempty .E₀
  obtain ⟨F⟩ := compactCurve_projectivePresentation_nonempty .E_g
  let X := compactPeriodOver .gaussian p hp
  let Y := compactOver .E₀
  let Z := compactOver .E_g
  let Q := productPresentation Y Z E F
  exact ⟨productPresentation X _ C (productPresentation X _ C (productPresentation X _ C Q))⟩

theorem gaussianCompactGraph_projective : Nonempty (Presentation (gaussianCompactGraph p hp)) := by
  obtain ⟨P⟩ := gaussianCompactProduct_projective p hp
  obtain ⟨Q⟩ := parameterLine_projective
  let T := productPresentation (A p hp) compactPeriodParameterLine P Q
  let g := graphInProduct p hp
  let e := Over.prodLeftIsoPullback (A p hp) compactPeriodParameterLine
  let j : (gaussianCompactGraph p hp).left ⟶ (A p hp ⨯ compactPeriodParameterLine).left :=
    g.imageι ≫ e.inv
  have hj : IsClosedImmersion j := by
    let : IsClosedImmersion g.imageι := inferInstanceAs (IsClosedImmersion g.ker.subschemeι)
    let : IsClosedImmersion e.inv := inferInstanceAs (IsClosedImmersion (Over.prodLeftIsoPullback (A p hp) compactPeriodParameterLine).inv)
    exact IsClosedImmersion.comp g.imageι e.inv
  have hBase : j ≫ (A p hp ⨯ compactPeriodParameterLine).hom = (gaussianCompactGraph p hp).hom := by
    rw [← (prod.fst (X := A p hp) (Y := compactPeriodParameterLine)).w]
    change (g.imageι ≫ e.inv) ≫ (prod.fst (X := A p hp) (Y := compactPeriodParameterLine)).left ≫
      (A p hp).hom = _
    rw [Category.assoc, Over.prodLeftIsoPullback_inv_fst_assoc]
    rfl
  refine ⟨⟨T.ambientDimension, j ≫ T.embedding, ?_, ?_⟩⟩
  · let : IsClosedImmersion T.embedding := T.closedImmersion
    infer_instance
  · rw [Category.assoc, T.over_base, hBase]

private theorem orderedCurve_smooth : Algebra.Smooth ℂ (OrderedCurveRing p) := by
  let R := UnbranchedBaseRing .gaussian p
  let : Algebra.Etale R (OrderedCurveRing p) := (unbranchedCover_finite_etale .gaussian p).1
  let : Algebra.Smooth ℂ ℂ[X] := Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv ℂ Unit)
  let : Algebra.Smooth ℂ[X] R := Algebra.Smooth.of_isLocalization_Away (coverBranchPolynomial .gaussian p)
  let : Algebra.Smooth ℂ R := Algebra.Smooth.comp ℂ ℂ[X] R
  exact Algebra.Smooth.comp ℂ R (OrderedCurveRing p)

private theorem auxiliaryOpen_smooth (b : AuxiliaryCurve) : Algebra.Smooth ℂ (AuxiliaryOpenRing b) := by
  let : Algebra.Smooth ℂ (AffineRing b) := affineRing_smooth b
  let : Algebra.Smooth (AffineRing b) (AuxiliaryOpenRing b) :=
    Algebra.Smooth.of_isLocalization_Away (auxiliaryOpenDenominator b)
  exact Algebra.Smooth.comp ℂ (AffineRing b) (AuxiliaryOpenRing b)

private theorem tensor_smooth (R S : Type) [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    [Algebra.Smooth ℂ R] [Algebra.Smooth ℂ S] : Algebra.Smooth ℂ (R ⊗[ℂ] S) :=
  Algebra.Smooth.comp ℂ R (R ⊗[ℂ] S)

private abbrev T₀ := AuxiliaryOpenRing .E₀ ⊗[ℂ] AuxiliaryOpenRing .E_g
private abbrev T₁ := OrderedCurveRing p ⊗[ℂ] T₀
private abbrev T₂ := OrderedCurveRing p ⊗[ℂ] T₁ p

private theorem finiteParameter_value (b : AuxiliaryCurve) : affineEmbedding b (finiteParameterCoordinate b) = parameter b := by
  change affineEmbedding b (algebraMap ℂ[X] (AffineRing b) X) = _
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ) (CurveField b), RatFunc.algebraMap_X]
  rfl

private theorem auxiliaryOpen_isDomain (b : AuxiliaryCurve) : IsDomain (AuxiliaryOpenRing b) := by
  have hx : finiteParameterCoordinate b ≠ 0 := by
    intro hz
    have he := congrArg (affineEmbedding b) hz
    rw [map_zero, finiteParameter_value] at he
    exact parameter_transcendental b (by rw [he]; exact isAlgebraic_zero)
  have h₁ : finiteParameterCoordinate b - 1 ≠ 0 := by
    intro hz
    have he := congrArg (affineEmbedding b) hz
    rw [map_zero, map_sub, map_one, finiteParameter_value, sub_eq_zero] at he
    exact parameter_transcendental b (by rw [he]; exact isAlgebraic_one)
  have hd : auxiliaryOpenDenominator b ≠ 0 := by
    cases b
    · exact hx
    · exact mul_ne_zero hx h₁
  exact IsLocalization.Away.isDomain (S := AuxiliaryOpenRing b) hd

theorem gaussianOrderedAffine_smooth : Smooth (U p).hom := by
  let : Algebra.Smooth ℂ (OrderedCurveRing p) := orderedCurve_smooth p
  let : Algebra.Smooth ℂ (AuxiliaryOpenRing .E₀) := auxiliaryOpen_smooth .E₀
  let : Algebra.Smooth ℂ (AuxiliaryOpenRing .E_g) := auxiliaryOpen_smooth .E_g
  let : Algebra.Smooth ℂ T₀ := tensor_smooth _ _
  let : Algebra.Smooth ℂ (T₁ p) := tensor_smooth _ _
  let : Algebra.Smooth ℂ (T₂ p) := tensor_smooth _ _
  let : Algebra.Smooth ℂ (OrderedAffineRing p) := tensor_smooth _ _
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ (OrderedAffineRing p))))
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr inferInstance)

include hp in
theorem gaussianOrderedAffine_isIntegral : IsIntegral (U p).left := by
  let : Fact (Irreducible (coverPolynomial .gaussian p)) := ⟨coverPolynomial_irreducible .gaussian p hp⟩
  let F := unbranchedToPeriodField .gaussian p
  let : IsDomain (OrderedCurveRing p) := (unbranchedToPeriodField_injective .gaussian p).isDomain F.toRingHom
  let : Algebra.Smooth ℂ (OrderedCurveRing p) := orderedCurve_smooth p
  let : Algebra.Smooth ℂ (AuxiliaryOpenRing .E₀) := auxiliaryOpen_smooth .E₀
  let : IsDomain (AuxiliaryOpenRing .E₀) := auxiliaryOpen_isDomain .E₀
  let : IsDomain (AuxiliaryOpenRing .E_g) := auxiliaryOpen_isDomain .E_g
  let : IsDomain T₀ := ClosedTensorDomain.isDomain
  let : IsDomain (T₁ p) := ClosedTensorDomain.isDomain
  let : IsDomain (T₂ p) := ClosedTensorDomain.isDomain
  let : IsDomain (OrderedAffineRing p) := ClosedTensorDomain.isDomain
  change IsIntegral (Spec (.of (OrderedAffineRing p)))
  infer_instance

theorem gaussianCompactGraph_isIntegral : IsIntegral (gaussianCompactGraph p hp).left := by
  let : IsIntegral (U p).left := gaussianOrderedAffine_isIntegral p hp
  exact Resolution.Blowups.Integral.SchemeImage.Construction.scheme_image_isIntegral (graphInProduct p hp)

#print axioms gaussianCompactGraph_projective
#print axioms gaussianCompactGraph_isIntegral
#print axioms gaussianOrderedAffine_smooth

end

end MumfordUpstream.GaussianAuxiliaryCurves
