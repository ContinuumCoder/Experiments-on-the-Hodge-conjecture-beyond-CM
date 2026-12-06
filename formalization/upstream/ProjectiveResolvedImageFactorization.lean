import MumfordUpstream.ProjectiveResolutionOfParameterGraph
import MumfordUpstream.ProjectiveResolutionDimension
import MumfordUpstream.BettiPushforwardComposition

/-! Resolve the scheme image of a morphism and close the graph of its
lift from the inverse image of the regular open. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Foundations.Scheme
open MumfordUpstream.ProjectiveResolutionDimension

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4096

private abbrev CS := Over ProjectiveSpace.complexBase

private theorem openImmersion_dense {A T : Scheme} [IrreducibleSpace T] [Nonempty A]
    (j : A ⟶ T) [IsOpenImmersion j] : DenseRange j :=
  j.isOpenEmbedding.isOpen_range.dense (range_nonempty j)

private theorem overHom_ext_on_open {U T X : CS} (u : U ⟶ T) (g h : T ⟶ X)
    [IsIntegral T.left] [Nonempty U.left] [IsOpenImmersion u.left] [IsSeparated X.hom]
    (H : u ≫ g = u ≫ h) : g = h := by
  apply Over.OverMorphism.ext
  let : IsDominant u.left := ⟨openImmersion_dense u.left⟩
  exact AlgebraicGeometry.ext_of_isDominant_of_isSeparated X.hom (g.w.trans h.w.symm)
    u.left (congrArg Over.Hom.left H)

private theorem openIso_from_common_source {U S T : CS}
    (u : U ⟶ S) (v : U ⟶ T) (r : S ⟶ T) (h : u ≫ r = v)
    [Nonempty U.left] [IsIntegral S.left] [IsIntegral T.left]
    [IsOpenImmersion u.left] [IsOpenImmersion v.left] :
    ∃ e : S.left.PartialIso T.left, e.source.ι ≫ r.left = e.iso.hom ≫ e.target.ι := by
  let S₀ := u.left.opensRange
  let T₀ := v.left.opensRange
  let a := IsOpenImmersion.isoOfRangeEq u.left S₀.ι (Scheme.Opens.range_ι S₀).symm
  let b := IsOpenImmersion.isoOfRangeEq v.left T₀.ι (Scheme.Opens.range_ι T₀).symm
  have ha : a.hom ≫ S₀.ι = u.left := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hb : b.hom ≫ T₀.ι = v.left := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let e : S.left.PartialIso T.left :=
    { source := S₀
      target := T₀
      dense_source := openImmersion_dense u.left
      dense_target := openImmersion_dense v.left
      iso := a.symm ≪≫ b }
  refine ⟨e,?_⟩
  change S₀.ι ≫ r.left = (a.inv ≫ b.hom) ≫ T₀.ι
  rw [Category.assoc, hb, ← show u.left ≫ r.left = v.left from congrArg Over.Hom.left h,
    ← ha, Category.assoc, Iso.inv_hom_id_assoc]

private theorem exists_graphOverBirationalTarget (Z D : Variety) {I : CS} [IsIntegral I.left]
    [IsSeparated I.hom] (p : Z.toOver ⟶ I) (hDense : DenseRange p.left) (π₀ : D.toOver ⟶ I)
    (e : D.carrier.PartialIso I.left) (he : e.source.ι ≫ π₀.left = e.iso.hom ≫ e.target.ι) :
    ∃ (R : Variety) (r : R.toOver ⟶ Z.toOver) (a : R.toOver ⟶ D.toOver),
      r ≫ p = a ≫ π₀ ∧
      ∃ e : R.carrier.PartialIso Z.carrier, e.source.ι ≫ r.left = e.iso.hom ≫ e.target.ι := by
  let V := p.left ⁻¹ᵁ e.target
  let U := Over.mk (V.ι ≫ Z.toOver.hom)
  let u : U ⟶ Z.toOver := Over.homMk V.ι rfl
  let _ : IsOpenImmersion u.left := inferInstanceAs (IsOpenImmersion V.ι)
  obtain ⟨y, hy, x, hx⟩ := hDense.inter_open_nonempty (e.target : Set I.left) e.target.isOpen
    e.dense_target.nonempty
  have hU : Nonempty U.left := ⟨⟨x,by change p.left x ∈ e.target; rwa [hx]⟩⟩
  have hRange : range (V.ι ≫ p.left) ⊆ range e.target.ι := by
    rintro _ ⟨t,rfl⟩
    exact ⟨⟨p.left t.val,t.property⟩,rfl⟩
  let k := IsOpenImmersion.lift e.target.ι (V.ι ≫ p.left) hRange
  have hk : k ≫ e.target.ι = V.ι ≫ p.left := IsOpenImmersion.lift_fac _ _ _
  let g := k ≫ e.iso.inv ≫ e.source.ι
  have hg : g ≫ π₀.left = V.ι ≫ p.left := by
    change (k ≫ e.iso.inv ≫ e.source.ι) ≫ π₀.left = _
    rw [Category.assoc,Category.assoc,he,Iso.inv_hom_id_assoc,hk]
  let v : U ⟶ D.toOver := Over.homMk g (by
    change g ≫ D.toOver.hom = V.ι ≫ Z.toOver.hom
    rw [← π₀.w,← Category.assoc,hg,Category.assoc,p.w])
  obtain ⟨R,ι,r,a,hι,hr,ha⟩ := exists_projectiveGraph Z u v D.presentation.projective inferInstance hU
  let _ : IsOpenImmersion ι.left := hι
  let _ : Nonempty U.left := hU
  let _ : IsIntegral R.toOver.left := R.property
  let _ : IsIntegral Z.toOver.left := Z.property
  have huv : v ≫ π₀ = u ≫ p := Over.OverMorphism.ext hg
  have H : ι ≫ (r ≫ p) = ι ≫ (a ≫ π₀) := by
    rw [← Category.assoc,← Category.assoc,hr,ha,huv]
  have hEq : r ≫ p = a ≫ π₀ := overHom_ext_on_open ι _ _ H
  have hBir : ∃ e : R.carrier.PartialIso Z.carrier,
      e.source.ι ≫ r.left = e.iso.hom ≫ e.target.ι := openIso_from_common_source ι u r hr
  exact ⟨R,r,a,hEq,hBir⟩

/-- The dimension of the scheme-theoretic image of a projective morphism. -/
def projectiveImageDimension {Z X : Variety} (f : Z.toOver ⟶ X.toOver) : ℕ := by
  let _ : IsIntegral Z.toOver.left := Z.property
  let _ : IsProper f.left := projectiveMap_isProper f
  let _ : IsIntegral f.left.image :=
    Resolution.Blowups.Integral.SchemeImage.Construction.scheme_image_isIntegral f.left
  exact TranscendenceDimension.schemeTranscendenceDimension (f.left.imageι ≫ X.toOver.hom)

/-- A projective morphism factors through a smooth resolution of its
scheme image after a birational modification of its source. -/
theorem exists_projectiveResolvedImageFactorization (Z X : Variety) (f : Z.toOver ⟶ X.toOver) :
    ∃ (R D : Variety) (r : R.toOver ⟶ Z.toOver) (a : R.toOver ⟶ D.toOver) (b : D.toOver ⟶ X.toOver),
      r ≫ f = a ≫ b ∧ D.complexDimension = projectiveImageDimension f ∧
      ∃ e : R.carrier.PartialIso Z.carrier, e.source.ι ≫ r.left = e.iso.hom ≫ e.target.ι := by
  let _ : IsIntegral X.toOver.left := X.property
  let _ : IsIntegral Z.toOver.left := Z.property
  let _ : IsProper f.left := projectiveMap_isProper f
  let _ : IsProper X.toOver.hom := X.presentation.isProper
  let I := Over.mk (f.left.imageι ≫ X.toOver.hom)
  let j : I ⟶ X.toOver := Over.homMk f.left.imageι rfl
  let p : Z.toOver ⟶ I := Over.homMk f.left.toImage (by
    change f.left.toImage ≫ f.left.imageι ≫ X.toOver.hom = _
    rw [← Category.assoc,Scheme.Hom.toImage_imageι,f.w])
  let _ : IsIntegral I.left :=
    Resolution.Blowups.Integral.SchemeImage.Construction.scheme_image_isIntegral f.left
  let Q := X.presentation.projective
  let P : SmoothProjective.ProjectivePresentation I.left I.hom :=
    ⟨Q.ambientDimension, j.left ≫ Q.embedding, by
      let _ : IsClosedImmersion Q.embedding := Q.closedImmersion
      let _ : IsClosedImmersion j.left := inferInstanceAs (IsClosedImmersion f.left.imageι)
      infer_instance, by
      rw [Category.assoc,Q.over_base]
      exact j.w⟩
  obtain ⟨D, π,hπ,_,⟨e,he⟩,_⟩ :=
    Resolution.Blowups.Strong.Construction.resolution_of_singularities I.left I.hom P
  let π₀ : D.toOver ⟶ I := Over.homMk π hπ
  let _ : IsSeparated I.hom := inferInstanceAs (IsSeparated (f.left.imageι ≫ X.toOver.hom))
  have hpDense : DenseRange p.left := (show IsDominant f.left.toImage from inferInstance).denseRange
  obtain ⟨R,r,a,hr,hBir⟩ := exists_graphOverBirationalTarget Z D p hpDense π₀ e he
  have hpj : p ≫ j = f := Over.OverMorphism.ext (Scheme.Hom.toImage_imageι f.left)
  have hEq : r ≫ f = a ≫ (π₀ ≫ j) := by
    rw [← hpj,← Category.assoc,hr,Category.assoc]
  have hD := schemeDimension_eq_of_birational π₀ e he
  exact ⟨R,D,r,a,π₀ ≫ j,hEq,hD,hBir⟩

#print axioms exists_projectiveResolvedImageFactorization

end

end Mumford.Betti
