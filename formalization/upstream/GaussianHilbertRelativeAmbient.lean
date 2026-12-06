import MumfordUpstream.GaussianHilbertRelativeProductSheet
import MumfordUpstream.GaussianSurfaceCoversFromHilbert
import MumfordUpstream.CurveEtaleRelativeDimension

/-! The Hilbert ambient on the preserved relative open is smooth
and proper over its actual smooth covering curve. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Polynomial TopologicalSpace
open Mumford.Cubic Mumford.Betti
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.CurveSmoothRelativeProductModel
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev A := Spec (.of ℂ[X])
private abbrev V (g : ℂ[X]) := PrimeSpectrum.basicOpen g
private abbrev S (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {P : Polynomial ℚ}
  (H : ProjectiveHilbertFamily (gaussianFiniteFamilyProjectivePresentation Y) P) (G : H.Components)
  (R : IrreducibleCloseds (reducedSupportScheme (H.componentSupport G))) (g : ℂ[X])

private abbrev ν := hilbertMultisectionMap H G R (V g)
private abbrev k := hilbertCoverBaseInclusion (V g)
private abbrev T := hilbertMultisectionOverAffine H G R (V g)
private abbrev Tc := hilbertMultisectionSource H G R (V g)
private abbrev X := gaussianFiniteFamily Y
private abbrev A₀ := Hilbert.Functor.ambient (X Y) (T Y H G R g)
private abbrev u := Hilbert.Functor.ambientProjection (X Y) (T Y H G R g)
private abbrev v := (prod.snd : T Y H G R g ⨯ X Y ⟶ X Y).left ≫ (gaussianAffineFamilyInclusion Y).left
private abbrev m := (ν Y H G R g).left ≫ (k g).left
private abbrev b := Y.parameter.left

variable (D : CompletedHilbertMultisection (ν Y H G R g) (k g) g)

private abbrev W := Y.parameter.left ⁻¹ᵁ S g
private abbrev N := relativeProductOpen D.parameter Y.parameter (W Y g)
private abbrev e := hilbertOpenAmbientIso Y H G R g D
private abbrev q := hilbertRelativeAmbientProjection Y H G R g D

/-- The relative ambient projection expressed over the complex base. -/
def hilbertRelativeAmbientOverProjection : N Y H G R g D ⟶ Tc Y H G R g :=
  Over.homMk (q Y H G R g D) (by
    let j := relativeProductOpenInclusion D.parameter Y.parameter (W Y g) ≫ relativeFirst D.parameter Y.parameter
    have h := hilbertOpenAmbientIso_fst Y H G R g D
    change (e Y H G R g D).hom ≫ j.left = u Y H G R g ≫ D.immersion.left at h
    change ((e Y H G R g D).inv ≫ u Y H G R g) ≫ (Tc Y H G R g).hom = _
    rw [Category.assoc,← D.immersion.w,← Category.assoc (u Y H G R g),← h]
    simp only [Category.assoc,Iso.inv_hom_id_assoc]
    exact j.w)

private theorem hilbertAmbientProjection_isProper : IsProper (u Y H G R g) := by
  let : IsProper Y.W.toOver.hom := Y.W.presentation.projective.isProper
  let : IsSeparated compactPeriodParameterLine.hom :=
    inferInstanceAs (IsSeparated (OAI.PiExponent.ProjectiveLine.structureMap ℂ))
  let : IsProper (Y.parameter.left ≫ compactPeriodParameterLine.hom) := Y.parameter.w.symm ▸ inferInstance
  let : IsProper Y.parameter.left := IsProper.of_comp Y.parameter.left compactPeriodParameterLine.hom
  exact MorphismProperty.of_isPullback (hilbertOpenAmbient_isPullback Y H G R g).flip inferInstance

theorem hilbertRelativeAmbientOverProjection_isProper : IsProper (hilbertRelativeAmbientOverProjection Y H G R g D).left := by
  let : IsProper (u Y H G R g) := hilbertAmbientProjection_isProper Y H G R g
  change IsProper ((e Y H G R g D).inv ≫ u Y H G R g)
  infer_instance

private theorem hilbertAmbientProjection_smooth (hs : Smooth ((b Y) ∣_ S g)) : Smooth (u Y H G R g) := by
  let t := (S g).ι
  let f := (b Y) ∣_ S g
  let I := (W Y g).ι
  let hl := hilbertOpenAmbient_isPullback Y H G R g
  have hr : Set.range (m Y H G R g) ⊆ Set.range t := by
    change Set.range ((ν Y H G R g).left ≫ (k g).left) ⊆ Set.range (S g).ι
    rw [Scheme.Opens.range_ι, Scheme.Hom.coe_opensRange, gaussianPrincipalParameterOpen_range]
    rintro _ ⟨x,rfl⟩
    exact ⟨((ν Y H G R g).left x).val,((ν Y H G R g).left x).property,rfl⟩
  let d := IsOpenImmersion.lift t (m Y H G R g) hr
  have hd : d ≫ t = m Y H G R g := IsOpenImmersion.lift_fac _ _ _
  let J := (isPullback_morphismRestrict (b Y) (S g)).flip
  have hComm : v Y H G R g ≫ b Y = (u Y H G R g ≫ d) ≫ t := by
    exact hl.w.symm.trans ((congrArg (u Y H G R g ≫ ·) hd.symm).trans (Category.assoc _ _ _).symm)
  let l := J.lift _ _ hComm
  have hL : l ≫ I = v Y H G R g := J.lift_fst _ _ _
  have hF : l ≫ f = u Y H G R g ≫ d := J.lift_snd _ _ _
  have hp : IsPullback (l ≫ I) (u Y H G R g) (b Y) (d ≫ t) := by
    rw [hL,hd]
    exact hl.flip
  exact MorphismProperty.of_isPullback (hp.of_right hF J) hs

theorem hilbertRelativeAmbientOverProjection_smooth (hs : Smooth ((b Y) ∣_ S g)) :
    Smooth (hilbertRelativeAmbientOverProjection Y H G R g D).left := by
  let : Smooth (u Y H G R g) := hilbertAmbientProjection_smooth Y H G R g hs
  change Smooth ((e Y H G R g D).inv ≫ u Y H G R g)
  infer_instance

include D in
theorem hilbertRelativeBase_smooth : Smooth (Tc Y H G R g).hom := by
  let : IsOpenImmersion D.immersion.left := D.openImmersion
  let : Smooth D.E.toOver.hom := D.E.presentation.smooth
  rw [← D.immersion.w]
  infer_instance

include D in
theorem hilbertRelativeBase_dimension [IsIntegral (Tc Y H G R g).left] :
    TranscendenceDimension.schemeTranscendenceDimension (Tc Y H G R g).hom = 1 := by
  let : IsOpenImmersion D.immersion.left := D.openImmersion
  let : IsIntegral D.E.toOver.left := D.E.property
  have h := OpenFunctionField.schemeTranscendenceDimension_openImmersion D.immersion.left D.E.toOver.hom
  rw [D.immersion.w] at h
  exact h.trans (D.E.complexDimension_eq_transcendenceDimension.symm.trans D.dimension)

#print axioms hilbertRelativeAmbientOverProjection_isProper
#print axioms hilbertRelativeAmbientOverProjection_smooth
#print axioms hilbertRelativeBase_dimension

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
