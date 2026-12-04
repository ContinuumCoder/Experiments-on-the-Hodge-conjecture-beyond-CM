import MumfordUpstream.GaussianSurfaceCoversFromHilbert
import MumfordUpstream.CurveRelativeProductBaseChange

/-! The ambient scheme of the selected Hilbert family is the actual
relative product on the canonical principal parameter open. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Polynomial TopologicalSpace
open Mumford.Cubic Mumford.Betti
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.CurveSmoothRelativeProductModel MumfordUpstream.CurveRelativeProductBaseChange
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev B := compactPeriodParameterLine
private abbrev A := Spec (.of ℂ[X])
private abbrev AH {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) := gaussianFiniteFamily Y
private abbrev V (g : ℂ[X]) : A.Opens := PrimeSpectrum.basicOpen g

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {P : Polynomial ℚ}
  (H : ProjectiveHilbertFamily (gaussianFiniteFamilyProjectivePresentation Y) P) (G : H.Components)
  (R : IrreducibleCloseds (reducedSupportScheme (H.componentSupport G))) (g : ℂ[X])

private abbrev T := hilbertMultisectionOverAffine H G R (V g)
private abbrev ν := hilbertMultisectionMap H G R (V g)
private abbrev k := hilbertCoverBaseInclusion (V g)
private abbrev hh := Hilbert.Functor.ambientProjection (AH Y) (T Y H G R g)
private abbrev vv := ((prod.snd : T Y H G R g ⨯ AH Y ⟶ AH Y).left ≫
  pullback.fst Y.parameter.left finiteParameterChartOver.left)

/-- The Hilbert parameter's product over the affine coordinate can be
formed using the original compact total space. -/
theorem hilbertOpenAmbient_isPullback :
    IsPullback (hh Y H G R g) (vv Y H G R g) ((ν Y H G R g).left ≫ (k g).left) Y.parameter.left := by
  let S := T Y H G R g
  let X := AH Y
  have h₁ := (Over.isPullback_of_binaryFan_isLimit _ (prodIsProd S X)).flip
  have h₂ := IsPullback.of_hasPullback Y.parameter.left finiteParameterChartOver.left
  have h := (h₁.paste_horiz h₂).flip
  change IsPullback (hh Y H G R g) (vv Y H G R g)
      (S.hom ≫ finiteParameterChartOver.left) Y.parameter.left at h
  have he : S.hom ≫ finiteParameterChartOver.left = (ν Y H G R g).left ≫ (k g).left := by
    exact Category.assoc (ν Y H G R g).left (V g).ι finiteParameterChartOver.left
  rw [he] at h
  exact h

variable (D : CompletedHilbertMultisection (ν Y H G R g) (k g) g)

private theorem principalRange : (k g).left.opensRange = (gaussianPrincipalParameterOpen g).opensRange := by
  apply Opens.ext
  change Set.range ((V g).ι ≫ finiteParameterChartOver.left) = Set.range (gaussianPrincipalParameterOpen g)
  rw [gaussianPrincipalParameterOpen_range]
  change Set.range (finiteParameterChartOver.left ∘ (V g).ι) = _
  rw [Set.range_comp, Scheme.Opens.range_ι]

private abbrev F := D.parameter
private abbrev gs := Y.parameter.left ⁻¹ᵁ (gaussianPrincipalParameterOpen g).opensRange
private abbrev incl {E : Variety} (a : E.toOver ⟶ B) := relativeProductOpenInclusion a Y.parameter (gs Y g)
private abbrev m := mapToRelative D.parameter.left Y.parameter.left D.immersion.left
  (ν Y H G R g).left (k g).left D.paramPullback

private theorem hilbertPullback_range :
    Set.range (m Y H G R g D) = Set.range (incl Y g D.parameter).left := by
  have h := mapToRelative_range D.parameter.left Y.parameter.left D.immersion.left
    (ν Y H G R g).left (k g).left D.paramPullback
  rw [principalRange g] at h
  exact h

/-- The actual restricted universal ambient scheme is isomorphic to the
open inverse image in the relative product of the compact models. -/
def hilbertOpenAmbientIso : Hilbert.Functor.ambient (AH Y) (T Y H G R g) ≅
    (relativeProductOpen (F Y H G R g D) Y.parameter (gs Y g)).left :=
  (hilbertOpenAmbient_isPullback Y H G R g).isoPullback ≪≫
    IsOpenImmersion.isoOfRangeEq _ _ (hilbertPullback_range Y H G R g D)

/-- The open ambient realization keeps the geometric projection to
the original compact covering curve. -/
@[reassoc] theorem hilbertOpenAmbientIso_fst :
    (hilbertOpenAmbientIso Y H G R g D).hom ≫
        (incl Y g D.parameter).left ≫ (relativeFirst D.parameter Y.parameter).left =
      hh Y H G R g ≫ D.immersion.left := by
  let h := hilbertOpenAmbient_isPullback Y H G R g
  let u := IsOpenImmersion.isoOfRangeEq _ _ (hilbertPullback_range Y H G R g D)
  change (h.isoPullback.hom ≫ u.hom) ≫ (incl Y g D.parameter).left ≫
    pullback.fst D.parameter.left Y.parameter.left = _
  rw [Category.assoc,IsOpenImmersion.isoOfRangeEq_hom_fac_assoc, mapToRelative_fst, h.isoPullback_hom_fst_assoc]

/-- The open ambient realization keeps the original projection to
the compact total family. -/
@[reassoc] theorem hilbertOpenAmbientIso_snd :
    (hilbertOpenAmbientIso Y H G R g D).hom ≫
        (incl Y g D.parameter).left ≫ (relativeSecond D.parameter Y.parameter).left = vv Y H G R g := by
  let h := hilbertOpenAmbient_isPullback Y H G R g
  let u := IsOpenImmersion.isoOfRangeEq _ _ (hilbertPullback_range Y H G R g D)
  change (h.isoPullback.hom ≫ u.hom) ≫ (incl Y g D.parameter).left ≫
    pullback.snd D.parameter.left Y.parameter.left = _
  rw [Category.assoc,IsOpenImmersion.isoOfRangeEq_hom_fac_assoc, mapToRelative_snd, h.isoPullback_hom_snd]

/-- The ideal sheaf of the literal base-changed universal family is
transported to an ideal sheaf on the smooth relative product. -/
def hilbertRelativeIdeal : (relativeProductOpen (F Y H G R g D) Y.parameter (gs Y g)).left.IdealSheafData :=
  ((hilbertMultisectionFamily H G R (V g)).val).comap (hilbertOpenAmbientIso Y H G R g D).inv

private abbrev J := (hilbertMultisectionFamily H G R (V g)).val

/-- Transporting the ideal preserves the literal closed subscheme. -/
def hilbertRelativeFamilyIso : (hilbertRelativeIdeal Y H G R g D).subscheme ≅
    (J Y H G R g).subscheme :=
  let e := (hilbertOpenAmbientIso Y H G R g D).inv
  (J Y H G R g).comapIso e ≪≫ asIso (pullback.snd e (J Y H G R g).subschemeι)

@[reassoc] theorem hilbertRelativeFamilyIso_inclusion :
    (hilbertRelativeFamilyIso Y H G R g D).hom ≫ (J Y H G R g).subschemeι =
      (hilbertRelativeIdeal Y H G R g D).subschemeι ≫ (hilbertOpenAmbientIso Y H G R g D).inv := by
  let e := (hilbertOpenAmbientIso Y H G R g D).inv
  let I := J Y H G R g
  change ((I.comapIso e).hom ≫ pullback.snd e I.subschemeι) ≫ I.subschemeι = (I.comap e).subschemeι ≫ e
  rw [Category.assoc, ← pullback.condition, I.comapIso_hom_fst_assoc]

def hilbertRelativeFamilyProjection : (hilbertRelativeIdeal Y H G R g D).subscheme ⟶ (T Y H G R g).left :=
  (hilbertRelativeIdeal Y H G R g D).subschemeι ≫
    (hilbertOpenAmbientIso Y H G R g D).inv ≫ hh Y H G R g

/-- The exact transported family remains flat, proper and locally
of finite presentation over the original Hilbert multisection. -/
theorem hilbertRelativeFamily_geometry :
    Flat (hilbertRelativeFamilyProjection Y H G R g D) ∧
    IsProper (hilbertRelativeFamilyProjection Y H G R g D) ∧
    LocallyOfFinitePresentation (hilbertRelativeFamilyProjection Y H G R g D) := by
  let v := (hilbertRelativeFamilyIso Y H G R g D).hom
  let q := Hilbert.Functor.familyProjection (AH Y) (J Y H G R g)
  have hc : v ≫ q = hilbertRelativeFamilyProjection Y H G R g D := by
    change v ≫ (J Y H G R g).subschemeι ≫ hh Y H G R g = _
    rw [← Category.assoc, show v ≫ _ = _ from hilbertRelativeFamilyIso_inclusion Y H G R g D,
      Category.assoc]
    rfl
  let h := hilbertMultisectionFamily_isFamily H G R (V g)
  let : Flat q := h.1
  let : IsProper q := h.2.1
  let : LocallyOfFinitePresentation q := h.2.2
  rw [← hc]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

#print axioms hilbertOpenAmbient_isPullback
#print axioms hilbertOpenAmbientIso
#print axioms hilbertOpenAmbientIso_fst
#print axioms hilbertOpenAmbientIso_snd
#print axioms hilbertRelativeIdeal
#print axioms hilbertRelativeFamily_geometry

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
