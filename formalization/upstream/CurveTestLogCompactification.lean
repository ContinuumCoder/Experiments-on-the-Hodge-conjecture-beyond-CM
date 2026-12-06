import MumfordUpstream.CompactSNCConnectedBasis
import MumfordUpstream.ComplexPointPullback
import MumfordUpstream.ProjectiveLineGenericSmoothness

/-! A log compactification of the actual inverse image of a smooth
parameter open, retaining the original morphism to the parameter line. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace
open Mumford.Betti Mumford.CurveConstantExtension
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.PiExponent

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

private abbrev CS := Over ProjectiveSpace.complexBase
private abbrev B := compactPeriodParameterLine
private abbrev A (W : Variety) (f : W.toOver ⟶ B) (U : B.left.Opens) :=
  openSchemeOver W.toOver (f.left ⁻¹ᵁ U)
private abbrev i (W : Variety) (f : W.toOver ⟶ B) (U : B.left.Opens) :=
  openSchemeInclusion W.toOver (f.left ⁻¹ᵁ U)
private abbrev topo := schemeComplexPointsFunctor.obj
private abbrev map {X Y : CS} (a : X ⟶ Y) := schemeComplexPointsFunctor.map a

/-- After log resolution along the removed fibres, the same parameter
open has a smooth restriction and a connected-intersection basis in the
smooth compact total space. -/
theorem exists_logCompactification_of_smoothParameterOpen
    (resolve : EquivariantProjectiveLogResolutionForInvolution)
    (W : Variety) (f : W.toOver ⟶ B) (hf : IsDominant f.left)
    (U : B.left.Opens) (hU : (U : Set B.left).Nonempty) (hS : Smooth (f.left ∣_ U)) :
    ∃ (R : Variety) (q : R.toOver ⟶ W.toOver) (v : A W f U ⟶ R.toOver),
      IsProper q.left ∧ IsOpenImmersion v.left ∧ v ≫ q = i W f U ∧
      IsPullback (𝟙 (A W f U).left) v.left (i W f U).left q.left ∧
      R.complexDimension = W.complexDimension ∧ IsDominant (q ≫ f).left ∧
      Smooth ((q ≫ f).left ∣_ U) ∧
      HasConnectedPreimageBasis ((Opens.map (map (q ≫ f))).obj (schemeAnalyticOpen B U)).inclusion' := by
  let O := f.left ⁻¹ᵁ U
  let j := i W f U
  obtain ⟨x,hx,⟨y,hy⟩⟩ := hf.denseRange.inter_open_nonempty U U.isOpen hU
  have hyO : y ∈ O := by change f.left y ∈ U; rwa [hy]
  let _ : Nonempty (A W f U).left := ⟨⟨y,hyO⟩⟩
  let _ : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion O.ι)
  let _ : IsIntegral W.toOver.left := W.property
  let _ : IsIntegral (A W f U).left := isIntegral_of_isOpenImmersion j.left
  let _ : Smooth W.toOver.hom := W.presentation.smooth
  have hA : Smooth (A W f U).hom := j.w ▸ inferInstanceAs (Smooth (j.left ≫ W.toOver.hom))
  let _ : IsDominant j.left := ⟨(dense_iff_closure_eq.mpr (genericPoint_spec W.carrier)).mono
    (singleton_subset_iff.mpr ⟨genericPoint (A W f U).left, genericPoint_eq_of_isOpenImmersion j.left⟩)⟩
  obtain ⟨R,q,v,_,hq,hv,hvq,hpb,_,_,⟨D⟩⟩ :=
    resolve j (𝟙 _) inferInstance hA W.property ⟨W.presentation.projective⟩
      inferInstance inferInstance (Category.id_comp _)
  let _ : IsOpenImmersion v.left := hv
  let _ : IsIntegral R.toOver.left := R.property
  have hd : R.complexDimension = W.complexDimension := by
    rw [R.complexDimension_eq_transcendenceDimension, W.complexDimension_eq_transcendenceDimension]
    change TranscendenceDimension.schemeTranscendenceDimension R.toOver.hom =
      TranscendenceDimension.schemeTranscendenceDimension W.toOver.hom
    exact (OpenFunctionField.schemeTranscendenceDimension_openImmersion v.left R.toOver.hom).symm.trans
      (v.w.trans j.w.symm ▸ OpenFunctionField.schemeTranscendenceDimension_openImmersion j.left W.toOver.hom)
  let g := q ≫ f
  have hg : IsDominant g.left := by
    let _ : IsDominant f.left := hf
    have h : v.left ≫ g.left = j.left ≫ f.left := by
      have he : v ≫ g = j ≫ f := by rw [← Category.assoc, hvq]
      exact congrArg Over.Hom.left he
    let _ : IsDominant (v.left ≫ g.left) := h.symm ▸ inferInstanceAs (IsDominant (j.left ≫ f.left))
    exact IsDominant.of_comp v.left g.left
  have hpb' : IsPullback (f.left ∣_ U) v.left U.ι g.left := by
    let v₀ : O.toScheme ⟶ R.toOver.left := v.left
    have hp : IsPullback (𝟙 O.toScheme) v₀ O.ι q.left := hpb
    have H := hp.flip.paste_vert (isPullback_morphismRestrict f.left U).flip
    change IsPullback (f.left ∣_ U) v₀ U.ι (q.left ≫ f.left)
    simpa only [Category.id_comp] using H.flip
  let e₀ := hpb'.isoPullback
  let h₁ := isPullback_morphismRestrict g.left U
  let e₁ := h₁.isoPullback
  let e := e₀ ≪≫ e₁.symm
  have hE : e.hom ≫ (g.left ∣_ U) = f.left ∣_ U := by
    have he₁ : e₁.inv ≫ (g.left ∣_ U) = pullback.fst U.ι g.left :=
      (congrArg (e₁.inv ≫ ·) h₁.isoPullback_hom_fst.symm).trans (Iso.inv_hom_id_assoc e₁ _)
    change (e₀.hom ≫ e₁.inv) ≫ (g.left ∣_ U) = _
    exact (Category.assoc _ _ _).trans
      ((congrArg (e₀.hom ≫ ·) he₁).trans hpb'.isoPullback_hom_fst)
  have hSm : Smooth (g.left ∣_ U) := by
    have h : g.left ∣_ U = e.inv ≫ (f.left ∣_ U) := by rw [← hE, Iso.inv_hom_id_assoc]
    let _ : Smooth (f.left ∣_ U) := hS
    rw [h]
    infer_instance
  refine ⟨R,q,v,hq,hv,hvq,hpb,hd,hg,hSm,?_⟩
  let V := schemeAnalyticOpen B U
  have hs : range (map v) = ((Opens.map (map g)).obj V : Set (topo R.toOver)) := by
    change range (schemeComplexPoints.map v) = (schemeComplexPoints.map g) ⁻¹' (V : Set (schemeComplexPoints B))
    rw [complexPoint_range_eq_preimage_of_pullback (𝟙 _) v j q hpb]
    rw [schemeComplexPoints.range_map_of_isOpenImmersion]
    ext x
    change (map q x).underlying ∈ range O.ι ↔ map g x ∈ V
    rw [Scheme.Opens.range_ι]
    rfl
  let V₀ : Opens (topo R.toOver) := ⟨range (map v),
    (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion v).isOpen_range⟩
  have hV : V₀ = (Opens.map (map g)).obj V := Opens.ext hs
  rw [← hV]
  exact D.hasConnectedPreimageBasis

#print axioms exists_logCompactification_of_smoothParameterOpen

end

end MumfordUpstream.GaussianWeierstrassGraphComparison

