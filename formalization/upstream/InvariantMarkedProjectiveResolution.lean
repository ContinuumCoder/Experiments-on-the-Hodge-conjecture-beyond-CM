import MumfordUpstream.InvariantProtectedImage
import MumfordUpstream.ProjectiveCommonResolutionFromGraph

/-! Equivariant smooth projective resolution of a marked projective pair. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Set Mumford.Betti
open OAI.AlgebraicGeometry.Resolution.Blowups
open EmbeddedStrictTransform.Construction

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Presentation (Z : CS) :=
  OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective.ProjectivePresentation Z.left Z.hom

private theorem involution_isIso {X : Scheme} (s : X ⟶ X) (h : s ≫ s = 𝟙 X) : IsIso s :=
  (show X ≅ X from ⟨s,s,h,h⟩).isIso_hom

theorem exists_equivariant_smooth_projective_marked_resolution {U Z : CS}
    (j : U ⟶ Z) (a : U ⟶ U) (s : Z ⟶ Z) (P : Presentation Z)
    [IsIntegral U.left] [IsIntegral Z.left] [Smooth U.hom] [IsOpenImmersion j.left]
    (hs : s ≫ s = 𝟙 _) (hj : j ≫ s = a ≫ j) :
    ∃ (W : Variety) (p : W.toOver ⟶ Z) (v : U ⟶ W.toOver) (d : W.toOver ⟶ W.toOver),
      IsProper p.left ∧ IsOpenImmersion v.left ∧ v ≫ p = j ∧
      IsPullback (𝟙 U.left) v.left j.left p.left ∧ d ≫ d = 𝟙 _ ∧
      v ≫ d = a ≫ v ∧ d ≫ p = p ≫ s := by
  obtain ⟨A,i,t,hA,hSmooth,⟨Q⟩,hi,ht,hAction⟩ :=
    exists_equivariantClosedEmbeddingIntoSmoothProduct P s hs
  let : IsIntegral A.left := hA
  let : Smooth A.hom := hSmooth
  let : IsClosedImmersion i.left := hi
  let : AlgebraicGeometry.IsNoetherian Z.left := P.isNoetherian
  by_cases hker : i.left.ker = ⊥
  · let : IsIso i.left := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hker
    let W : Variety := ⟨⟨Z.left,Z.hom,P,i.w ▸ inferInstanceAs (Smooth (i.left ≫ A.hom))⟩,
      inferInstance⟩
    exact ⟨W,𝟙 _,j,s,inferInstance,inferInstance,Category.comp_id _,IsPullback.id_horiz _,
      hs,hj,(Category.comp_id _).trans (Category.id_comp _).symm⟩
  have ht' : t.left ≫ t.left = 𝟙 A.left := congrArg Over.Hom.left ht
  have hs' : s.left ≫ s.left = 𝟙 Z.left := congrArg Over.Hom.left hs
  let : IsIso t.left := involution_isIso _ ht'
  let : IsIso s.left := involution_isIso _ hs'
  have hAction' : i.left ≫ t.left = s.left ≫ i.left := congrArg Over.Hom.left hAction
  have hiInv : i.left.ker.comap t.left = i.left.ker := by
    exact ClosedCarrierCenters.Construction.kernel_comap_of_closed_pullback i.left i.left s.left t.left
      (IsPullback.of_vert_isIso ⟨hAction'⟩)
  let C : Set A.left := i.left '' (range j.left)ᶜ
  have hClosed : IsClosed C := i.left.isClosedEmbedding.isClosedMap _ j.left.isOpenEmbedding.isOpen_range.isClosed_compl
  let O : A.left.Opens := ⟨Cᶜ,hClosed.isOpen_compl⟩
  let B := i.left ⁻¹ᵁ O
  have hRange : (B : Set Z.left) = range j.left := by
    ext x
    change i.left x ∉ i.left '' (range j.left)ᶜ ↔ x ∈ range j.left
    rw [i.left.isClosedEmbedding.injective.mem_set_image]
    exact not_not
  let m := IsOpenImmersion.isoOfRangeEq j.left B.ι (by
    rw [Scheme.Opens.range_ι,hRange])
  have hm : m.hom ≫ B.ι = j.left := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let : Nonempty B.toScheme := ⟨m.hom (Classical.choice inferInstance)⟩
  let : IsIntegral B.toScheme := isIntegral_of_isOpenImmersion m.inv
  have hGround : m.hom ≫ B.ι ≫ (i.left ≫ A.hom) = U.hom := by
    rw [← Category.assoc,hm,i.w,j.w]
  let : Smooth (B.ι ≫ (i.left ≫ A.hom)) := by
    have he : B.ι ≫ (i.left ≫ A.hom) = m.inv ≫ U.hom := by
      apply (cancel_epi m.hom).1
      rw [hGround,← Category.assoc m.hom m.inv,m.hom_inv_id,Category.id_comp]
    rw [he]
    infer_instance
  let u : B.toScheme ⟶ B.toScheme := m.inv ≫ a.left ≫ m.hom
  have hu : m.hom ≫ u = a.left ≫ m.hom := by
    dsimp only [u]
    rw [← Category.assoc m.hom m.inv,m.hom_inv_id,Category.id_comp]
  have hMark : (B.ι ≫ i.left) ≫ t.left = u ≫ (B.ι ≫ i.left) := by
    apply (cancel_epi m.hom).1
    have h := congrArg Over.Hom.left (show (j ≫ i) ≫ t = a ≫ (j ≫ i) by
      rw [Category.assoc,hAction,← Category.assoc j s,hj,Category.assoc])
    change (j.left ≫ i.left) ≫ t.left = a.left ≫ (j.left ≫ i.left) at h
    rw [← Category.assoc m.hom u,hu]
    simpa only [Category.assoc,← hm] using h
  obtain ⟨V,π,q,tV,⟨PV⟩,hπ,hπO,hq,hsmooth,htV,htSq,hqSign⟩ :=
    exists_projective_equivariant_smooth_protected_image A.hom Q i.left hker O t.left t.w ht'
      hiInv u hMark
  let : IsProper π := hπ
  let : IsIso (π ∣_ O) := hπO
  have hqEq := ProtectedOpenLiftUniqueness.Construction.eq_embeddedStrictOpenMap_of_over π i.left O q hq
  subst q
  let q := embeddedStrictOpenMap π i.left O
  let p := embeddedStrictToBase π i.left O
  obtain ⟨d,hd,hdOpen,hdSq⟩ := image_lift_involution q u tV htSq hqSign.symm
  let W : Variety := ⟨⟨q.image,q.imageι ≫ π ≫ A.hom,
    embeddedStrictTransformProjectivePresentation π i.left O PV,hsmooth⟩,
    embeddedStrictTransform_isIntegral π i.left O⟩
  have hp : p ≫ i.left = q.imageι ≫ π := embeddedStrictToBase_over π i.left O
  have hpBase : p ≫ Z.hom = W.structureMap := by rw [← i.w,← Category.assoc,hp]; rfl
  let p' : W.toOver ⟶ Z := Over.homMk p hpBase
  let v : U ⟶ W.toOver := Over.homMk (m.hom ≫ q.toImage) (by
    change (m.hom ≫ q.toImage) ≫ q.imageι ≫ π ≫ A.hom = U.hom
    rw [Category.assoc,← Category.assoc q.toImage,Scheme.Hom.toImage_imageι,← Category.assoc q,
      embeddedStrictOpenMap_over,Category.assoc,i.w]
    rw [← Category.assoc,hm,j.w])
  let d' : W.toOver ⟶ W.toOver := Over.homMk d (by
    change d ≫ q.imageι ≫ π ≫ A.hom = q.imageι ≫ π ≫ A.hom
    rw [← Category.assoc,hd,Category.assoc,← Category.assoc tV,htV,Category.assoc, t.w])
  have hv : v.left ≫ p = j.left := by
    change (m.hom ≫ q.toImage) ≫ p = j.left
    rw [Category.assoc,embeddedStrictOpenMap_toImage_over,hm]
  let : IsOpenImmersion q.toImage := inferInstance
  let : IsOpenImmersion v.left := inferInstanceAs (IsOpenImmersion (m.hom ≫ q.toImage))
  have hVRange : v.left.opensRange = p ⁻¹ᵁ j.left.opensRange := by
    have hO : j.left.opensRange = B := Opens.ext hRange.symm
    rw [hO,← embeddedStrictOpenMap_toImage_opensRange π i.left O]
    apply Opens.ext
    change range (m.hom ≫ q.toImage) = range q.toImage
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨m.hom x,rfl⟩
    · rintro ⟨x,rfl⟩
      refine ⟨m.inv x,?_⟩
      change q.toImage ((m.inv ≫ m.hom) x) = q.toImage x
      rw [m.inv_hom_id]
      rfl
  refine ⟨W,p',v,d',embeddedStrictToBase_isProper π i.left O,inferInstance,
    Over.OverMorphism.ext hv,IsOpenImmersion.isPullback (𝟙 _) v.left j.left p
      (hv.trans (Category.id_comp _).symm) hVRange.symm,
    Over.OverMorphism.ext hdSq,?_,?_⟩
  · apply Over.OverMorphism.ext
    change (m.hom ≫ q.toImage) ≫ d = a.left ≫ (m.hom ≫ q.toImage)
    rw [Category.assoc,hdOpen,← Category.assoc m.hom u,hu,Category.assoc]
  · apply Over.OverMorphism.ext
    change d ≫ p = p ≫ s.left
    apply (cancel_mono i.left).1
    rw [Category.assoc,hp,← Category.assoc,hd,Category.assoc,htV,← Category.assoc q.imageι,
      ← hp,Category.assoc,Category.assoc,hAction']

#print axioms exists_equivariant_smooth_projective_marked_resolution

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
