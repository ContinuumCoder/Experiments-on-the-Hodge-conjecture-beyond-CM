import MumfordUpstream.ProperStrictTransform
import Mumford.CubicSupportedModification

/-! The strict transform agrees with the original divisor on the unchanged open of a modification. -/

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits
open Mumford.Cubic.Toric
open MumfordUpstream.CubicAlgebraicDivisorOverlap

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

theorem strictTransform_outside_isPullback {X Y : Scheme.{0}} (M : OpenModification X) (d : Y ⟶ X)
    [IsClosedImmersion d] [QuasiCompact (strictTransformParameter M.toBase d M.outside)] :
    ∃ f : pullback M.outside.ι d ⟶ strictTransformScheme M.toBase d M.outside,
      IsPullback f (pullback.fst M.outside.ι d) (strictTransformInclusion M.toBase d M.outside) M.outsideInclusion := by
  let U := M.outside
  let k := M.outsideInclusion
  let a := pullback.fst U.ι d
  let b := pullback.snd U.ι d
  let p := pullback.fst M.toBase d
  let t := pullback.snd M.toBase d
  let V := strictTransformOffOpen M.toBase d U
  have hk : k ≫ M.toBase = U.ι := M.modelInclusion_toBase true
  have hV : IsPullback b a d (k ≫ M.toBase) := by
    rw [hk]
    exact (IsPullback.of_hasPullback U.ι d).flip
  let r := pullback.lift (a ≫ k) b (by rw [Category.assoc]; exact hV.w.symm)
  have hr₀ : r ≫ p = a ≫ k := pullback.lift_fst _ _ _
  have hr₁ : r ≫ t = b := pullback.lift_snd _ _ _
  have hT : IsPullback (r ≫ t) a d (k ≫ M.toBase) := hr₁.symm ▸ hV
  have hR := hT.of_right hr₀ (IsPullback.of_hasPullback M.toBase d).flip
  let : IsOpenImmersion r := MorphismProperty.of_isPullback hR.flip inferInstance
  have hRange : r.opensRange = V := by
    have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback hR.flip (⊤ : U.toScheme.Opens)
    rw [Scheme.Hom.preimage_top,Scheme.Hom.image_top_eq_opensRange,Scheme.Hom.image_top_eq_opensRange] at h
    have h' := M.outsideInclusion_preimage
    rw [U.opensRange_ι] at h'
    rw [h,← h',← Scheme.Hom.comp_preimage]
    rfl
  let E := IsOpenImmersion.isoOfRangeEq r V.ι (by
    rw [← Scheme.Hom.coe_opensRange,hRange,← Scheme.Hom.coe_opensRange,V.opensRange_ι])
  have hE : E.hom ≫ V.ι = r := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have H : IsPullback E.hom a (strictTransformParameter M.toBase d U) k := by
    apply IsPullback.of_horiz_isIso_mono
    constructor
    change E.hom ≫ V.ι ≫ p = a ≫ k
    rw [← Category.assoc,hE,hr₀]
  let : IsClosedImmersion a := inferInstanceAs (IsClosedImmersion (pullback.fst U.ι d))
  obtain ⟨g,hg⟩ := schemeImage_openBaseChange _ _ _ _ H.flip
  let E' := asIso a.toImage
  refine ⟨E'.hom ≫ g,hg.of_iso E'.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_⟩
  · simp
  · change a.imageι ≫ 𝟙 _ = E'.inv ≫ a
    have he : E'.hom ≫ a.imageι = a := a.toImage_imageι
    calc
      a.imageι ≫ 𝟙 _ = a.imageι := Category.comp_id _
      _ = E'.inv ≫ (E'.hom ≫ a.imageι) := (E'.inv_hom_id_assoc _).symm
      _ = E'.inv ≫ a := congrArg (E'.inv ≫ ·) he
  · simp only [Iso.refl_hom,Category.comp_id,Category.id_comp]
    rfl
  · simp only [Iso.refl_hom,Category.comp_id,Category.id_comp]
    rfl

#print axioms strictTransform_outside_isPullback

end
end AlgebraicGeometry
