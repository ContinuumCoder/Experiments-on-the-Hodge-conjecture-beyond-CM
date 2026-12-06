import MumfordUpstream.CurveRelativeProductSmoothOpen
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemeClosed
import OAI.AlgebraicGeometry.Divisors.LineBundles.Finite.PointSupport

/-! Dimensions and analytic metrizability on the smooth relative open
under a finite cover that may have ramification. -/

namespace MumfordUpstream.CurveSmoothRelativeProductModel

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Mumford.Betti
open Mumford.GeometricCorrespondences (nativeProduct)
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

private abbrev CS := Over ProjectiveSpace.complexBase

variable {S : CS} [IsSeparated S.hom] {E X : Variety}
  (a : E.toOver ⟶ S) (b : X.toOver ⟶ S) (U : S.left.Opens)

private abbrev V := b.left ⁻¹ᵁ U
private abbrev W := relativeProductOpen a b (V b U)
private abbrev P := relativeProductOpenSecond a b (V b U)

def relativeProductOpenFirst :
    W a b U ⟶ openSchemeOver E.toOver (a.left ⁻¹ᵁ U) := by
  let j := (a.left ⁻¹ᵁ U).ι
  let d := relativeProductOpenInclusion a b (V b U) ≫ relativeFirst a b
  have hRange : Set.range d.left ⊆ Set.range j := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    have hx := x.property
    change b.left ((relativeSecond a b).left
      ((relativeProductOpenInclusion a b (V b U)).left x)) ∈ U at hx
    change a.left ((relativeFirst a b).left ((relativeProductOpenInclusion a b (V b U)).left x)) ∈ U
    have h := congrArg (fun f => f.left) (relative_over a b)
    exact congrArg (fun f => f ((relativeProductOpenInclusion a b (V b U)).left x)) h ▸ hx
  refine Over.homMk (IsOpenImmersion.lift j d.left hRange) ?_
  change IsOpenImmersion.lift j d.left hRange ≫ j ≫ E.toOver.hom = _
  rw [← Category.assoc, IsOpenImmersion.lift_fac]
  exact d.w

@[reassoc] theorem relativeProductOpenFirst_inclusion :
    (relativeProductOpenFirst a b U).left ≫ (a.left ⁻¹ᵁ U).ι =
      (relativeProductOpenInclusion a b (V b U)).left ≫ (relativeFirst a b).left :=
  IsOpenImmersion.lift_fac _ _ _

theorem relativeProductOpenFirst_smooth [Smooth (b.left ∣_ U)] :
    Smooth (relativeProductOpenFirst a b U).left := by
  let e := restrictedRelativeProductIso a b U
  have hF : e.hom ≫ (relativeProductOpenFirst a b U).left = pullback.fst (a.left ∣_ U) (b.left ∣_ U) := by
    apply (cancel_mono (a.left ⁻¹ᵁ U).ι).mp
    rw [Category.assoc, relativeProductOpenFirst_inclusion]
    let g := a.left ∣_ U
    let k := b.left ∣_ U
    let hCart : IsPullback (pullback.fst g k)
        (pullback.snd g k ≫ (V b U).ι) (g ≫ U.ι) b.left :=
      ((IsPullback.of_hasPullback g k).flip.paste_horiz (isPullback_morphismRestrict b.left U).flip).flip
    let m := MumfordUpstream.CurveRelativeProductBaseChange.mapToRelative a.left b.left
      (a.left ⁻¹ᵁ U).ι g U.ι (isPullback_morphismRestrict a.left U)
    change e.hom ≫ (relativeProductOpenInclusion a b (V b U)).left ≫ pullback.fst a.left b.left = _
    have he : e.hom ≫ (relativeProductOpenInclusion a b (V b U)).left = hCart.isoPullback.hom ≫ m := by
      let i := ((relativeSecond a b).left ⁻¹ᵁ V b U).ι
      change (hCart.isoPullback.hom ≫ (IsOpenImmersion.isoOfRangeEq m i _).hom) ≫ i = _
      exact (Category.assoc _ _ _).trans
        (congrArg (fun f => hCart.isoPullback.hom ≫ f) (IsOpenImmersion.isoOfRangeEq_hom_fac m i _))
    rw [← Category.assoc e.hom, he, Category.assoc,
      MumfordUpstream.CurveRelativeProductBaseChange.mapToRelative_fst, hCart.isoPullback_hom_fst_assoc]
  have he : e.inv ≫ pullback.fst (a.left ∣_ U) (b.left ∣_ U) = (relativeProductOpenFirst a b U).left := by
    rw [← hF, e.inv_hom_id_assoc]
  exact he ▸ inferInstanceAs (Smooth (e.inv ≫ pullback.fst (a.left ∣_ U) (b.left ∣_ U)))

theorem relativeProductOpenSecond_isSurjective (hSurj : Function.Surjective (a.left ∣_ U)) :
    Function.Surjective (P a b U).left := by
  let e := restrictedRelativeProductIso a b U
  let p := pullback.snd (a.left ∣_ U) (b.left ∣_ U)
  let : Surjective (a.left ∣_ U) := ⟨hSurj⟩
  have h : e.hom ≫ (P a b U).left = p := restrictedRelativeProductIso_snd a b U
  intro y
  obtain ⟨z, hz⟩ := p.surjective y
  exact ⟨e.hom z, (congrArg (fun f => f z) h).trans hz⟩

theorem relativeProductOpen_dimension (hSurj : Function.Surjective (a.left ∣_ U))
    [IsIntegral (W a b U).left] [IsFinite (P a b U).left] [Nonempty (V b U)] :
    TranscendenceDimension.schemeTranscendenceDimension (W a b U).hom = X.complexDimension := by
  let f := (P a b U).left
  let X₀ := openSchemeOver X.toOver (V b U)
  let : IsIntegral X.toOver.left := X.property
  let : IsIntegral X₀.left := isIntegral_of_isOpenImmersion (V b U).ι
  let s := relativeProductOpenSecond_isSurjective a b U hSurj
  have hη : f (genericPoint (W a b U).left) = genericPoint X₀.left := by
    have h := (genericPoint_spec (W a b U).left).image f.continuous
    rw [Set.image_univ, Set.range_eq_univ.mpr s, closure_univ] at h
    exact h.eq (genericPoint_spec X₀.left)
  have h := OAI.AlgebraicGeometry.Divisors.LineBundles.Finite.PointSupport.BundleCycles.schemeDimension_eq_of_finite
    f hη X₀.hom
  rw [(P a b U).w] at h
  exact h.symm.trans ((OpenFunctionField.schemeTranscendenceDimension_openImmersion (V b U).ι X.toOver.hom).trans
    X.complexDimension_eq_transcendenceDimension.symm)

theorem relativeProductOpen_noetherian : IsNoetherian (W a b U).left := by
  let i := relativeInclusion a b
  let : IsNoetherian (nativeProduct E X).toOver.left := (nativeProduct E X).presentation.projective.isNoetherian
  let : IsLocallyNoetherian (relativeProduct a b).left := LocallyOfFiniteType.isLocallyNoetherian i.left
  let : CompactSpace (relativeProduct a b).left := QuasiCompact.compactSpace_of_compactSpace i.left
  let : IsNoetherian (relativeProduct a b).left := ⟨⟩
  let j := relativeProductOpenInclusion a b (V b U)
  let : IsLocallyNoetherian (W a b U).left := LocallyOfFiniteType.isLocallyNoetherian j.left
  let : CompactSpace (W a b U).left := QuasiCompact.compactSpace_of_compactSpace j.left
  exact ⟨⟩

theorem relativeProductOpen_metrizable :
    MetrizableSpace (schemeComplexPoints (W a b U)) := by
  let i := relativeInclusion a b
  let : MetrizableSpace (schemeComplexPoints (nativeProduct E X).toOver) :=
    inferInstanceAs (MetrizableSpace (nativeProduct E X).analyticSpace)
  let : MetrizableSpace (schemeComplexPoints (relativeProduct a b)) :=
    (schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion i).isEmbedding.metrizableSpace
  let j := relativeProductOpenInclusion a b (V b U)
  exact (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion j).isEmbedding.metrizableSpace

#print axioms relativeProductOpen_dimension
#print axioms relativeProductOpen_noetherian
#print axioms relativeProductOpen_metrizable

end
end MumfordUpstream.CurveSmoothRelativeProductModel
