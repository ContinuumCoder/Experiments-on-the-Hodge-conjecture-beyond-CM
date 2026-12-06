import MumfordUpstream.CurveRelativeProductBaseChange
import MumfordUpstream.CurveRationalFibreIntegrality
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! The smooth, finite covering locus of the relative product. -/

namespace MumfordUpstream.CurveSmoothRelativeProductModel

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Mumford.Betti
open MumfordUpstream.CurveRelativeProductBaseChange
open MumfordUpstream.CurveRationalFibreIntegrality
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicGeometry.Foundations.Scheme

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private abbrev CS := Over ProjectiveSpace.complexBase

variable {S : CS} {E X : Variety} (a : E.toOver ⟶ S) (b : X.toOver ⟶ S) (U : S.left.Opens)

private abbrev α := a.left ∣_ U
private abbrev β := b.left ∣_ U
private abbrev V := b.left ⁻¹ᵁ U

private theorem restrict_openProduct_isPullback :
    IsPullback (pullback.fst (α a U) (β b U))
      (pullback.snd (α a U) (β b U) ≫ (V b U).ι) ((α a U) ≫ U.ι) b.left :=
  ((IsPullback.of_hasPullback (α a U) (β b U)).flip.paste_horiz
    (isPullback_morphismRestrict b.left U).flip).flip

private abbrev compactMap := mapToRelative a.left b.left (a.left ⁻¹ᵁ U).ι (α a U) U.ι
  (isPullback_morphismRestrict a.left U)

private theorem compactMap_range : Set.range (compactMap a b U) =
    Set.range (((relativeSecond a b).left ⁻¹ᵁ (V b U)).ι) := by
  have hU : U.ι.opensRange = U := by
    apply Opens.ext
    exact Scheme.Opens.range_ι U
  have h := mapToRelative_range a.left b.left (a.left ⁻¹ᵁ U).ι (α a U) U.ι
    (isPullback_morphismRestrict a.left U)
  rw [hU] at h
  exact h

/-- Restricting the compact relative product is the product of the two
actual restricted schemes over the parameter open. -/
def restrictedRelativeProductIso : pullback (α a U) (β b U) ≅
    (relativeProductOpen a b (V b U)).left :=
  (restrict_openProduct_isPullback a b U).isoPullback ≪≫
    IsOpenImmersion.isoOfRangeEq (compactMap a b U) _ (compactMap_range a b U)

@[reassoc] theorem restrictedRelativeProductIso_snd :
    (restrictedRelativeProductIso a b U).hom ≫ (relativeProductOpenSecond a b (V b U)).left =
      pullback.snd (α a U) (β b U) := by
  apply (cancel_mono (V b U).ι).mp
  have h₁ : (relativeProductOpenSecond a b (V b U)).left ≫ (V b U).ι =
      (relativeProductOpenInclusion a b (V b U)).left ≫ (relativeSecond a b).left :=
    morphismRestrict_ι (relativeSecond a b).left (V b U)
  rw [Category.assoc, h₁, ← Category.assoc]
  let h := restrict_openProduct_isPullback a b U
  let j := ((relativeSecond a b).left ⁻¹ᵁ (V b U)).ι
  let e := IsOpenImmersion.isoOfRangeEq (compactMap a b U) j (compactMap_range a b U)
  change ((h.isoPullback.hom ≫ e.hom) ≫ j) ≫ pullback.snd a.left b.left = _
  rw [Category.assoc h.isoPullback.hom, IsOpenImmersion.isoOfRangeEq_hom_fac,
    Category.assoc, mapToRelative_snd, h.isoPullback_hom_snd]

/-- The relative product over a smooth curve is smooth even where that
curve is ramified over the original parameter. -/
theorem relativeProductOpen_finiteSmooth_geometry [IsFinite (α a U)]
    [Smooth (β b U)] [IntegralRationalFibres (β b U) (U.ι ≫ S.hom)]
    [Nonempty (a.left ⁻¹ᵁ U)] :
    IsFinite (relativeProductOpenSecond a b (V b U)).left ∧
      Smooth (relativeProductOpen a b (V b U)).hom ∧ IsIntegral (relativeProductOpen a b (V b U)).left := by
  let e := restrictedRelativeProductIso a b U
  let f := (relativeProductOpenSecond a b (V b U)).left
  have he : e.inv ≫ pullback.snd (α a U) (β b U) = f := by
    rw [← restrictedRelativeProductIso_snd a b U]
    exact e.inv_hom_id_assoc f
  let : IsFinite f := he ▸ inferInstanceAs (IsFinite (e.inv ≫ pullback.snd (α a U) (β b U)))
  let : IsIntegral E.toOver.left := E.property
  let : IsIntegral (a.left ⁻¹ᵁ U).toScheme := isIntegral_of_isOpenImmersion (a.left ⁻¹ᵁ U).ι
  let : Smooth E.toOver.hom := E.presentation.smooth
  have hα : α a U ≫ U.ι ≫ S.hom = (a.left ⁻¹ᵁ U).ι ≫ E.toOver.hom := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, a.w]
  let : Smooth (α a U ≫ U.ι ≫ S.hom) :=
    hα.symm ▸ inferInstanceAs (Smooth ((a.left ⁻¹ᵁ U).ι ≫ E.toOver.hom))
  let : LocallyOfFiniteType (α a U ≫ U.ι ≫ S.hom) := inferInstance
  let : IsIntegral (pullback (β b U) (α a U)) :=
    smooth_pullback_isIntegral (β b U) (U.ι ≫ S.hom) (α a U)
  let eSwap := pullbackSymmetry (α a U) (β b U)
  let : Nonempty (pullback (α a U) (β b U) : Scheme.{0}) :=
    ⟨eSwap.inv (Classical.choice inferInstance)⟩
  let : IsIntegral (pullback (α a U) (β b U)) := isIntegral_of_isOpenImmersion eSwap.hom
  let : Nonempty (relativeProductOpen a b (V b U)).left := ⟨e.hom (Nonempty.some inferInstance)⟩
  have hS : Smooth (relativeProductOpen a b (V b U)).hom := by
    have hβ : β b U ≫ U.ι ≫ S.hom = (openSchemeOver X.toOver (V b U)).hom := by
      rw [← Category.assoc, morphismRestrict_ι, Category.assoc, b.w]
      rfl
    have hComp : e.inv ≫ pullback.fst (α a U) (β b U) ≫ α a U ≫ U.ι ≫ S.hom =
        (relativeProductOpen a b (V b U)).hom := by
      rw [← Category.assoc (pullback.fst (α a U) (β b U)), pullback.condition,
        Category.assoc (pullback.snd (α a U) (β b U)), hβ, ← Category.assoc, he]
      exact (relativeProductOpenSecond a b (V b U)).w
    exact hComp ▸ inferInstanceAs
      (Smooth (e.inv ≫ pullback.fst (α a U) (β b U) ≫ (α a U ≫ U.ι ≫ S.hom)))
  exact ⟨‹_›, hS, isIntegral_of_isOpenImmersion e.inv⟩

/-- The actual restriction above the chosen open is finite étale over
the restricted family. Its integrality uses the actual complex fibres. -/
theorem relativeProductOpen_geometry [IsFinite (α a U)] [Etale (α a U)]
    [Smooth (β b U)] [IntegralRationalFibres (β b U) (U.ι ≫ S.hom)]
    [Nonempty (a.left ⁻¹ᵁ U)] :
    IsFinite (relativeProductOpenSecond a b (V b U)).left ∧
    Etale (relativeProductOpenSecond a b (V b U)).left ∧
    Smooth (relativeProductOpen a b (V b U)).hom ∧ IsIntegral (relativeProductOpen a b (V b U)).left := by
  let e := restrictedRelativeProductIso a b U
  let f := (relativeProductOpenSecond a b (V b U)).left
  have he : e.inv ≫ pullback.snd (α a U) (β b U) = f := by
    rw [← restrictedRelativeProductIso_snd a b U]
    exact e.inv_hom_id_assoc f
  let : IsFinite f := he ▸ inferInstanceAs (IsFinite (e.inv ≫ pullback.snd (α a U) (β b U)))
  let : Etale f := he ▸ inferInstanceAs (Etale (e.inv ≫ pullback.snd (α a U) (β b U)))
  let : Smooth X.toOver.hom := X.presentation.smooth
  let : Smooth (openSchemeOver X.toOver (V b U)).hom := by
    change Smooth ((V b U).ι ≫ X.toOver.hom)
    infer_instance
  have hS : Smooth (relativeProductOpen a b (V b U)).hom := by
    rw [← (relativeProductOpenSecond a b (V b U)).w]
    change Smooth (f ≫ (openSchemeOver X.toOver (V b U)).hom)
    infer_instance
  let : IsIntegral E.toOver.left := E.property
  let : IsIntegral (a.left ⁻¹ᵁ U).toScheme := isIntegral_of_isOpenImmersion (a.left ⁻¹ᵁ U).ι
  let : Smooth E.toOver.hom := E.presentation.smooth
  let : LocallyOfFiniteType (α a U ≫ U.ι ≫ S.hom) := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, a.w]
    infer_instance
  let : IsIntegral (pullback (β b U) (α a U)) :=
    smooth_pullback_isIntegral (β b U) (U.ι ≫ S.hom) (α a U)
  let eSwap := pullbackSymmetry (α a U) (β b U)
  let : Nonempty (pullback (α a U) (β b U) : Scheme.{0}) :=
    ⟨eSwap.inv (Classical.choice inferInstance)⟩
  let : IsIntegral (pullback (α a U) (β b U)) := isIntegral_of_isOpenImmersion eSwap.hom
  let : Nonempty (relativeProductOpen a b (V b U)).left := ⟨e.hom (Nonempty.some inferInstance)⟩
  exact ⟨‹_›,‹_›,hS,isIntegral_of_isOpenImmersion e.inv⟩

#print axioms relativeProductOpen_geometry
#print axioms relativeProductOpen_finiteSmooth_geometry

end
end MumfordUpstream.CurveSmoothRelativeProductModel
