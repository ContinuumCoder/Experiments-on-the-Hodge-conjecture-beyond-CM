import MumfordUpstream.NormalizedHilbertMultisection
import MumfordUpstream.GaussianAffineFamilyPoints
import MumfordUpstream.CurveRelativeProductSmoothOpen
import MumfordUpstream.CurveRelativeProductFiniteDimension
import OAI.AlgebraicGeometry.Divisors.LineBundles.Finite.PointSupport

/-! The Hilbert family over the normalized curve is the actual
relative product on the smooth open of the compact Gaussian family. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Mumford.Betti Mumford.Cubic
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.PointedFiniteCurveNormalization
open MumfordUpstream.CurveRelativeProductBaseChange MumfordUpstream.CurveSmoothRelativeProductModel
open MumfordUpstream.CurveRationalFibreIntegrality
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev A := gaussianAffineParameterLine
private abbrev L := compactPeriodParameterLine
private abbrev S (d : ℂ[X]) := (gaussianPrincipalParameterOpen d).opensRange
private abbrev V (d : ℂ[X]) : A.left.Opens := PrimeSpectrum.basicOpen d

private instance : IsIntegral A.left := inferInstanceAs (IsIntegral (Spec (.of ℂ[X])))
private instance : IsSeparated L.hom :=
  inferInstanceAs (IsSeparated (OAI.PiExponent.ProjectiveLine.structureMap ℂ))

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)
  {P : Polynomial ℚ} (H : ProjectiveHilbertFamily (gaussianFiniteFamilyProjectivePresentation Y) P)
  (D : H.Components) (R : IrreducibleCloseds (reducedSupportScheme (H.componentSupport D)))
  (d : ℂ[X]) {E : Variety} (b : E.toOver ⟶ L)
  (i : normalizedCurveOverComplex (hilbertCurveMap H D R) ⟶ E.toOver)

private abbrev T := normalizedHilbertSource H D R d
private abbrev N := normalizedHilbertParameter H D R
private abbrev n := (normalizedHilbertParameterOpen H D R d).ι
private abbrev k := (hilbertCoverBaseInclusion (V d)).left
private abbrev r := (N Y H D R).hom ∣_ V d
private abbrev j := n Y H D R d ≫ i.left
private abbrev F := gaussianFiniteFamily Y
private abbrev Z := hilbertCurveTotal A.hom (F Y) (T Y H D R d)
private abbrev W := relativeProductOpen b Y.parameter (Y.parameter.left ⁻¹ᵁ S d)
private abbrev u := relativeProductOpenInclusion b Y.parameter (Y.parameter.left ⁻¹ᵁ S d)

variable (h : IsPullback (N Y H D R).hom i.left finiteParameterChartOver.left b.left)

include h in
theorem normalizedHilbertOpenBase_isPullback :
    IsPullback (r Y H D R d) (j Y H D R d i) (k d) b.left :=
  (isPullback_morphismRestrict (N Y H D R).hom (V d)).paste_vert h

private theorem rawAmbient_isPullback :
    IsPullback (Hilbert.Functor.ambientProjection (F Y) (T Y H D R d))
      ((prod.snd : T Y H D R d ⨯ F Y ⟶ F Y).left ≫ pullback.fst Y.parameter.left finiteParameterChartOver.left)
      (r Y H D R d ≫ k d) Y.parameter.left := by
  let C := T Y H D R d
  let X := F Y
  have h₁ := (Over.isPullback_of_binaryFan_isLimit _ (prodIsProd C X)).flip
  have h₂ := IsPullback.of_hasPullback Y.parameter.left finiteParameterChartOver.left
  have hs := (h₁.paste_horiz h₂).flip
  have hT : C.hom ≫ finiteParameterChartOver.left = r Y H D R d ≫ k d := by
    change ((n Y H D R d) ≫ (N Y H D R).hom) ≫ finiteParameterChartOver.left =
      (r Y H D R d) ≫ (V d).ι ≫ finiteParameterChartOver.left
    rw [← morphismRestrict_ι (N Y H D R).hom (V d), Category.assoc]
  rwa [← hT]

theorem normalizedHilbertAmbientProjection_smooth
    (hSmooth : Smooth (Y.parameter.left ∣_ S d)) :
    Smooth (Hilbert.Functor.ambientProjection (F Y) (T Y H D R d)) := by
  let k₀ := k d
  let q := Hilbert.Functor.ambientProjection (F Y) (T Y H D R d)
  let t := r Y H D R d
  let f := Y.parameter.left
  let x := (prod.snd : T Y H D R d ⨯ F Y ⟶ F Y).left ≫ pullback.fst f finiteParameterChartOver.left
  let sq := (rawAmbient_isPullback Y H D R d).flip
  let v := pullback.snd f k₀
  let w : (Z Y H D R d).left ⟶ pullback f k₀ :=
    pullback.lift x (q ≫ t) (sq.w.trans (Category.assoc q t k₀).symm)
  have hw : w ≫ pullback.fst f k₀ = x := pullback.lift_fst _ _ _
  have hv : w ≫ v = q ≫ t := pullback.lift_snd _ _ _
  have hOuter : IsPullback (w ≫ pullback.fst f k₀) q f (t ≫ k₀) := hw.symm ▸ sq
  have hCart : IsPullback w q v t := hOuter.of_right hv (IsPullback.of_hasPullback f k₀)
  have hRange : k₀.opensRange = S d := hilbertCoverBaseInclusion_principalRange d
  have hS : Smooth v := (MorphismProperty.arrow_mk_iso_iff (P := @Smooth)
    (morphismRestrictOpensRange f k₀)).mp (hRange.symm ▸ hSmooth)
  exact MorphismProperty.of_isPullback (P := @Smooth) hCart hS

private abbrev m := mapToRelative b.left Y.parameter.left (j Y H D R d i)
  (r Y H D R d) (k d) (normalizedHilbertOpenBase_isPullback Y H D R d b i h)

private theorem normalizedRange :
    Set.range (m Y H D R d b i h) = Set.range (u Y d b).left := by
  have hRange := mapToRelative_range b.left Y.parameter.left (j Y H D R d i)
    (r Y H D R d) (k d) (normalizedHilbertOpenBase_isPullback Y H D R d b i h)
  rw [hilbertCoverBaseInclusion_principalRange] at hRange
  exact hRange

def normalizedHilbertAmbientIso : (Z Y H D R d).left ≅ (W Y d b).left :=
  (rawAmbient_isPullback Y H D R d).isoPullback ≪≫
    IsOpenImmersion.isoOfRangeEq _ _ (normalizedRange Y H D R d b i h)

@[reassoc] theorem normalizedHilbertAmbientIso_toCurve :
    (normalizedHilbertAmbientIso Y H D R d b i h).hom ≫ (u Y d b).left ≫
      (relativeFirst b Y.parameter).left =
      Hilbert.Functor.ambientProjection (F Y) (T Y H D R d) ≫ j Y H D R d i := by
  let hs := rawAmbient_isPullback Y H D R d
  let e := IsOpenImmersion.isoOfRangeEq _ _ (normalizedRange Y H D R d b i h)
  change (hs.isoPullback.hom ≫ e.hom) ≫ (u Y d b).left ≫ pullback.fst b.left Y.parameter.left = _
  rw [Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac_assoc, mapToRelative_fst, hs.isoPullback_hom_fst_assoc]

@[reassoc] theorem normalizedHilbertAmbientIso_toFamily :
    (normalizedHilbertAmbientIso Y H D R d b i h).hom ≫ (u Y d b).left ≫
      (relativeSecond b Y.parameter).left =
      (prod.snd : T Y H D R d ⨯ F Y ⟶ F Y).left ≫ pullback.fst Y.parameter.left finiteParameterChartOver.left := by
  let hs := rawAmbient_isPullback Y H D R d
  let e := IsOpenImmersion.isoOfRangeEq _ _ (normalizedRange Y H D R d b i h)
  change (hs.isoPullback.hom ≫ e.hom) ≫ (u Y d b).left ≫ pullback.snd b.left Y.parameter.left = _
  rw [Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac_assoc, mapToRelative_snd, hs.isoPullback_hom_snd]

def normalizedHilbertAmbientOverIso : Z Y H D R d ≅ W Y d b :=
  Over.isoMk (normalizedHilbertAmbientIso Y H D R d b i h) (by
    let e := normalizedHilbertAmbientIso Y H D R d b i h
    have h₀ : (u Y d b).left ≫ (relativeSecond b Y.parameter).left ≫ Y.W.toOver.hom = (W Y d b).hom :=
      (Category.assoc _ _ _).symm.trans (u Y d b ≫ relativeSecond b Y.parameter).w
    have h₁ := normalizedHilbertAmbientIso_toFamily_assoc Y H D R d b i h Y.W.toOver.hom
    change e.hom ≫ (W Y d b).hom =
      Hilbert.Functor.ambientProjection (F Y) (T Y H D R d) ≫ (T Y H D R d).hom ≫ A.hom
    rw [← h₀, h₁]
    change (prod.snd : T Y H D R d ⨯ F Y ⟶ F Y).left ≫ (gaussianAffineFamilyInclusion Y).left ≫
      Y.W.toOver.hom = _
    rw [(gaussianAffineFamilyInclusion Y).w]
    let p₁ : T Y H D R d ⨯ F Y ⟶ T Y H D R d := prod.fst
    let p₂ : T Y H D R d ⨯ F Y ⟶ F Y := prod.snd
    have hp : p₂.left ≫ (F Y).hom = p₁.left ≫ (T Y H D R d).hom := p₂.w.trans p₁.w.symm
    exact (Category.assoc p₂.left (F Y).hom A.hom).symm.trans
      ((congrArg (fun f => f ≫ A.hom) hp).trans
        (Category.assoc p₁.left (T Y H D R d).hom A.hom)))

include h in
theorem normalizedHilbertCompactCover_surjective
    [IsFinite (hilbertCurveMap H D R)] (hη : genericPoint A.left ∈ Set.range (hilbertCurveMap H D R)) :
    Function.Surjective (b.left ∣_ S d) := by
  let f := hilbertCurveMap H D R
  let π := Normalization.Scheme.normalizationMap (reducedSupportScheme R)
  let : IsFinite π := (normalization_finite_curve_geometry f hη).1
  let : IsFinite (π ≫ f) := inferInstance
  let : IsDominant (π ≫ f) := by
    refine ⟨?_⟩
    rw [denseRange_iff_closure_range]
    apply Set.eq_univ_of_univ_subset
    rw [← genericPoint_spec A.left]
    apply closure_mono
    apply Set.singleton_subset_iff.mpr
    obtain ⟨x, hx⟩ := hη
    obtain ⟨y, hy⟩ := Normalization.Scheme.normalizationMap_surjective (reducedSupportScheme R) x
    exact ⟨y, (congrArg f hy).trans hx⟩
  have hs : Function.Surjective (r Y H D R d) := by
    intro x
    obtain ⟨t, ht⟩ := (π ≫ f).surjective ((V d).ι x)
    refine ⟨⟨t, ?_⟩, ?_⟩
    · change (π ≫ f) t ∈ V d
      rw [ht]
      exact x.property
    · apply (V d).ι.injective
      rw [← Scheme.Hom.comp_apply, morphismRestrict_ι]
      exact ht
  intro x
  have hx : (S d).ι x ∈ Set.range (k d) := by
    change (S d).ι x ∈ (k d).opensRange
    rw [hilbertCoverBaseInclusion_principalRange]
    exact x.property
  obtain ⟨z, hz⟩ := hx
  obtain ⟨t, ht⟩ := hs z
  let w := j Y H D R d i t
  have hw : b.left w = (S d).ι x := by
    have hW := congrArg (fun f => f t) (normalizedHilbertOpenBase_isPullback Y H D R d b i h).w
    exact hW.symm.trans ((congrArg (k d) ht).trans hz)
  refine ⟨⟨w, ?_⟩, ?_⟩
  · change b.left w ∈ S d
    rw [hw]
    exact x.property
  · apply (S d).ι.injective
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι]
    exact hw

include h in
theorem normalizedHilbertAmbient_geometry
    [IsFinite b.left] [IsFinite (hilbertCurveMap H D R)]
    [Nonempty (b.left ⁻¹ᵁ S d)] [Nonempty (Y.parameter.left ⁻¹ᵁ S d)]
    (hη : genericPoint A.left ∈ Set.range (hilbertCurveMap H D R))
    (hSmooth : Smooth (Y.parameter.left ∣_ S d))
    (hInt : IntegralRationalFibres (Y.parameter.left ∣_ S d) ((S d).ι ≫ L.hom)) :
    ∃ hI : IsIntegral (Z Y H D R d).left, letI := hI;
      Smooth (Z Y H D R d).hom ∧ IsNoetherian (Z Y H D R d).left ∧
        MetrizableSpace (schemeComplexPoints (Z Y H D R d)) ∧
        TranscendenceDimension.schemeTranscendenceDimension (Z Y H D R d).hom = Y.W.complexDimension := by
  let e := normalizedHilbertAmbientOverIso Y H D R d b i h
  let U := S d
  let : IsFinite (b.left ∣_ U) := MorphismProperty.of_isPullback
    (P := @IsFinite) (isPullback_morphismRestrict b.left U).flip inferInstance
  let : Smooth (Y.parameter.left ∣_ U) := hSmooth
  let : IntegralRationalFibres (Y.parameter.left ∣_ U) (U.ι ≫ L.hom) := hInt
  have hG := relativeProductOpen_finiteSmooth_geometry b Y.parameter U
  let : IsIntegral (W Y d b).left := hG.2.2
  let : IsFinite (relativeProductOpenSecond b Y.parameter (Y.parameter.left ⁻¹ᵁ U)).left := hG.1
  let : Nonempty (Z Y H D R d).left :=
    ⟨e.inv.left (Classical.choice (inferInstanceAs (Nonempty (W Y d b).left)))⟩
  let hI : IsIntegral (Z Y H D R d).left := isIntegral_of_isOpenImmersion e.hom.left
  let : IsIntegral (Z Y H D R d).left := hI
  let : Smooth (W Y d b).hom := hG.2.1
  have hSm : Smooth (Z Y H D R d).hom := e.hom.w ▸
    inferInstanceAs (Smooth (e.hom.left ≫ (W Y d b).hom))
  let : IsNoetherian (W Y d b).left := relativeProductOpen_noetherian b Y.parameter U
  let : IsLocallyNoetherian (Z Y H D R d).left := LocallyOfFiniteType.isLocallyNoetherian e.hom.left
  let : CompactSpace (Z Y H D R d).left := QuasiCompact.compactSpace_of_compactSpace e.hom.left
  let : MetrizableSpace (schemeComplexPointsFunctor.obj (W Y d b)) := relativeProductOpen_metrizable b Y.parameter U
  have hMet : MetrizableSpace (schemeComplexPoints (Z Y H D R d)) :=
    (TopCat.homeoOfIso (schemeComplexPointsFunctor.mapIso e)).isEmbedding.metrizableSpace
  have hSurj := normalizedHilbertCompactCover_surjective Y H D R d b i h hη
  have hD := relativeProductOpen_dimension b Y.parameter U hSurj
  have hDim := OpenFunctionField.schemeTranscendenceDimension_openImmersion e.hom.left (W Y d b).hom
  rw [e.hom.w] at hDim
  exact ⟨hI, hSm, ⟨⟩, hMet, hDim.trans hD⟩

#print axioms normalizedHilbertOpenBase_isPullback
#print axioms normalizedHilbertAmbientOverIso
#print axioms normalizedHilbertAmbientProjection_smooth
#print axioms normalizedHilbertAmbient_geometry

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
