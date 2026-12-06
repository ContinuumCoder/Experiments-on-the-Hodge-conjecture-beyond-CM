import MumfordUpstream.InvariantPrincipalizationGeometry
import MumfordUpstream.InvariantMarkedProjectiveResolution
import MumfordUpstream.InvariantBlowupInvolution
import MumfordUpstream.ProjectiveInvolutionResolutionReduction

/-! The actual boundary atlas on an equivariant log compactification. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Set Mumford.Betti
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Presentation (Z : CS) :=
  OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective.ProjectivePresentation Z.left Z.hom

/-- A finite coordinate atlas whose labelled divisors cover exactly the
complement of the marked open. -/
def HasNativeSNCAtlas {U : CS} (W : Variety) (j : U ⟶ W.toOver) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (D : β → W.carrier.IdealSheafData),
    Nonempty (Global.MonomialBoundaryAtlas.Construction.GlobalMonomialBoundaryAtlas
      W.structureMap D [Finset.univ]) ∧
    ∀ x : W.carrier, x ∉ range j.left ↔ ∃ i, x ∈ (D i).support

/-- Equivariant principalization of the reduced complement of a marked
open in an already smooth projective compactification. -/
theorem exists_equivariant_snc_atlas_of_smooth_pair {U : CS} (X : Variety)
    (j : U ⟶ X.toOver) (a : U ⟶ U) (s : X.toOver ⟶ X.toOver)
    [IsIntegral U.left] [IsOpenImmersion j.left]
    (hs : s ≫ s = 𝟙 _) (hMark : j ≫ s = a ≫ j) :
    ∃ (W : Variety) (p : W.toOver ⟶ X.toOver) (v : U ⟶ W.toOver) (d : W.toOver ⟶ W.toOver),
      IsProper p.left ∧ IsOpenImmersion v.left ∧ v ≫ p = j ∧
      IsPullback (𝟙 U.left) v.left j.left p.left ∧ d ≫ d = 𝟙 _ ∧ v ≫ d = a ≫ v ∧
      d ≫ p = p ≫ s ∧ HasNativeSNCAtlas W v := by
  let : IsIntegral X.toOver.left := X.property
  let O := j.left.opensRange
  let S : Closeds X.toOver.left := ⟨(O : Set X.toOver.left)ᶜ, O.isOpen.isClosed_compl⟩
  let I := Scheme.IdealSheafData.vanishingIdeal S
  have hSupport : I.support = S := rfl
  have hI : I ≠ ⊥ := by
    intro h
    obtain ⟨x⟩ := (inferInstance : Nonempty U.left)
    have hw : j.left x ∉ I.support := by
      rw [hSupport]
      exact fun h => h ⟨x,rfl⟩
    rw [h,Scheme.IdealSheafData.support_bot] at hw
    exact hw trivial
  have hs' : s.left ≫ s.left = 𝟙 _ := congrArg Over.Hom.left hs
  let e : X.toOver.left ≅ X.toOver.left := ⟨s.left,s.left,hs',hs'⟩
  let : IsIso s.left := e.isIso_hom
  have hMap : Set.MapsTo s.left O O := by
    rintro _ ⟨x,rfl⟩
    exact ⟨a.left x,(congrArg (fun f : U ⟶ X.toOver => f.left x) hMark).symm⟩
  have hO : O ≤ I.support.compl := by
    rw [hSupport]
    exact fun x hx h => h hx
  let K := I * I.comap s.left
  obtain ⟨hK,hInv,hOpen⟩ := invariantOrbitCenter s.left hs' I hI O hO hMap
  have hOpenEq : K.support.compl = O := by
    apply le_antisymm _ hOpen
    intro x hx
    have hxI : x ∉ I.support := fun hxI =>
      hx (Scheme.IdealSheafData.support_antitone (show K ≤ I from fun V => Ideal.mul_le_left) hxI)
    rw [hSupport] at hxI
    exact not_not.mp hxI
  obtain ⟨Y,g,π,r,β,hβ,D,hY,hg,⟨PY⟩,hπ,hπg,hrπ,hrSq,hIso,hAtlas,hBoundary⟩ :=
    exists_projective_invariant_principalization X.structureMap X.presentation.projective
      K hK s.left hs' s.w hInv
  let : Fintype β := hβ
  let W : Variety := ⟨⟨Y,g,PY,hg⟩,hY⟩
  let : IsIntegral W.toOver.left := hY
  have hsOver : s.left ≫ X.structureMap = X.structureMap := s.w
  have hr : r ≫ g = g := by rw [← hπg,← Category.assoc,hrπ,Category.assoc,hsOver]
  let d : W.toOver ⟶ W.toOver := Over.homMk r hr
  let p : W.toOver ⟶ X.toOver := Over.homMk π hπg
  have hIso' : IsIso (π ∣_ O) := by rwa [hOpenEq] at hIso
  let : IsIso (π ∣_ O) := hIso'
  let k := j.left.isoOpensRange
  let b := k.hom ≫ inv (π ∣_ O) ≫ (π ⁻¹ᵁ O).ι
  have hB : b ≫ π = j.left := by
    change (k.hom ≫ inv (π ∣_ O) ≫ (π ⁻¹ᵁ O).ι) ≫ π = j.left
    rw [Category.assoc,Category.assoc,← morphismRestrict_ι,IsIso.inv_hom_id_assoc]
    exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let v : U ⟶ W.toOver := Over.homMk b (by
    change b ≫ g = U.hom
    rw [← hπg,← Category.assoc,hB]
    exact j.w)
  let : IsOpenImmersion v.left := inferInstanceAs (IsOpenImmersion b)
  have hR : v.left.opensRange = π ⁻¹ᵁ O := by
    change (k.hom ≫ inv (π ∣_ O) ≫ (π ⁻¹ᵁ O).ι).opensRange = _
    rw [Scheme.Hom.opensRange_comp_of_isIso,Scheme.Hom.opensRange_comp_of_isIso,Scheme.Opens.opensRange_ι]
  have hPull : IsPullback (𝟙 U.left) v.left j.left p.left :=
    IsOpenImmersion.isPullback _ _ _ _ (hB.trans (Category.id_comp _).symm) hR.symm
  let : IsDominant v.left := ⟨(dense_iff_closure_eq.mpr (genericPoint_spec W.carrier)).mono
    (singleton_subset_iff.mpr ⟨genericPoint U.left, genericPoint_eq_of_isOpenImmersion v.left⟩)⟩
  let : IsProper π := hπ
  have ha : a.left ≫ a.left = 𝟙 U.left := by
    apply (cancel_mono j.left).1
    have hm : j.left ≫ s.left = a.left ≫ j.left := congrArg Over.Hom.left hMark
    rw [Category.assoc,← hm,← Category.assoc,← hm,Category.assoc,hs',Category.comp_id,Category.id_comp]
  have hSign := comparison_is_involution_on_marked_modification j.left a.left s.left v.left π r
    hPull ha hs' (congrArg Over.Hom.left hMark) hrπ
  refine ⟨W,p,v,d,hπ,inferInstance,Over.OverMorphism.ext hB,hPull,
    Over.OverMorphism.ext hrSq,Over.OverMorphism.ext hSign.1,Over.OverMorphism.ext hrπ,?_⟩
  refine ⟨β,hβ,D,hAtlas,?_⟩
  intro x
  have hEq : x ∉ range v.left ↔ π x ∈ K.support := by
    change x ∉ v.left.opensRange ↔ _
    rw [hR,← hOpenEq]
    exact not_not
  exact hEq.trans (hBoundary x)

/-- The marked projective resolution with the deck involution and the
actual coordinate atlas of its reduced boundary. -/
theorem exists_equivariant_projective_marked_snc_atlas {U Y : CS}
    (i : U ⟶ Y) (s : U ⟶ U) (P : Presentation Y)
    [IsIntegral U.left] [Smooth U.hom] [IsOpenImmersion i.left] (hs : s ≫ s = 𝟙 _) :
    ∃ (W : Variety) (p : W.toOver ⟶ Y) (v : U ⟶ W.toOver) (d : W.toOver ⟶ W.toOver),
      IsProper p.left ∧ IsOpenImmersion v.left ∧ v ≫ p = i ∧
      IsPullback (𝟙 U.left) v.left i.left p.left ∧ d ≫ d = 𝟙 _ ∧ v ≫ d = s ≫ v ∧
      HasNativeSNCAtlas W v := by
  obtain ⟨Z,j,p₀,t,hZ,⟨Q⟩,hj,hp₀,hjp,hPull₀,ht,hjSign⟩ :=
    exists_equivariantProjectiveMarkedGraph i s inferInstance P inferInstance hs
  let : IsIntegral Z.left := hZ
  let : IsOpenImmersion j.left := hj
  let : IsProper p₀.left := hp₀
  obtain ⟨X,p₁,v₁,t₁,hp₁,hv₁,hv₁p,hPull₁,ht₁,hSign₁,_⟩ :=
    exists_equivariant_smooth_projective_marked_resolution j s t Q ht hjSign
  let : IsOpenImmersion v₁.left := hv₁
  let : IsProper p₁.left := hp₁
  obtain ⟨W,p₂,v,d,hp₂,hv,hvp,hPull₂,hd,hSign,_,hAtlas⟩ :=
    exists_equivariant_snc_atlas_of_smooth_pair X v₁ s t₁ ht₁ hSign₁
  let : IsProper p₂.left := hp₂
  refine ⟨W,p₂ ≫ p₁ ≫ p₀,v,d,?_,hv,?_,?_,hd,hSign,hAtlas⟩
  · change IsProper (p₂.left ≫ p₁.left ≫ p₀.left)
    infer_instance
  · rw [← Category.assoc v p₂,hvp,← Category.assoc v₁ p₁,hv₁p,hjp]
  · change IsPullback (𝟙 U.left) v.left i.left (p₂.left ≫ p₁.left ≫ p₀.left)
    simpa only [Category.id_comp] using hPull₂.paste_horiz (hPull₁.paste_horiz hPull₀)

#print axioms exists_equivariant_snc_atlas_of_smooth_pair
#print axioms exists_equivariant_projective_marked_snc_atlas

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
