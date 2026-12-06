import MumfordUpstream.GaussianEquivariantSNCBoundary
import MumfordUpstream.ProjectiveCommonResolutionFromGraph

/-! Reduce equivariant compactification of a marked open to equivariant
log resolution of a projective pair with regular involution. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Mumford.Cubic Mumford.Betti

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Presentation (Y : CS) :=
  OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective.ProjectivePresentation Y.left Y.hom

/-- Equivariant log resolution for a projective pair whose involution
is already regular on the compactification. -/
def ProjectivePairSNCResolutionWithInvolution : Prop :=
  ∀ {U Y : CS} (i : U ⟶ Y) (s : U ⟶ U) (t : Y ⟶ Y),
    IsIntegral U.left → Smooth U.hom → IsIntegral Y.left → Nonempty (Presentation Y) →
    IsOpenImmersion i.left → IsDominant i.left → t ≫ t = 𝟙 _ → i ≫ t = s ≫ i →
    ∃ (W : Variety) (π : W.toOver ⟶ Y) (v : U ⟶ W.toOver) (d : W.toOver ⟶ W.toOver),
      IsProper π.left ∧ IsOpenImmersion v.left ∧ v ≫ π = i ∧
      IsPullback (𝟙 U.left) v.left i.left π.left ∧ d ≫ d = 𝟙 _ ∧
      v ≫ d = s ≫ v ∧ d ≫ π = π ≫ t ∧ Nonempty (CompactSNCBoundary W v)

theorem equivariantProjectiveLogResolutionForInvolution_of_projectivePairs
    (resolution : ProjectivePairSNCResolutionWithInvolution) :
    EquivariantProjectiveLogResolutionForInvolution := by
  intro U Y i s hU hSmooth _ hY hOpen _ hs
  obtain ⟨Z,j,p,t,hZ,hProj,hj,hp,hji,hPull,ht,hjt⟩ :=
    Mumford.Betti.exists_equivariantProjectiveMarkedGraph i s hU hY.some hOpen hs
  let : IsIntegral Z.left := hZ
  let : IsIntegral U.left := hU
  let : IsOpenImmersion j.left := hj
  let : IsProper p.left := hp
  have hd : IsDominant j.left := ⟨(dense_iff_closure_eq.mpr (genericPoint_spec Z.left)).mono
    (singleton_subset_iff.mpr ⟨genericPoint U.left, genericPoint_eq_of_isOpenImmersion j.left⟩)⟩
  obtain ⟨W,q,v,d,hq,hv,hvj,hPull',hSq,hSign,_,hBoundary⟩ :=
    resolution j s t hU hSmooth hZ hProj hj hd ht hjt
  let : IsProper q.left := hq
  refine ⟨W,q ≫ p,v,d,?_,hv,?_,?_,hSq,hSign,hBoundary⟩
  · change IsProper (q.left ≫ p.left)
    infer_instance
  · rw [← Category.assoc,hvj,hji]
  · change IsPullback (𝟙 U.left) v.left i.left (q.left ≫ p.left)
    simpa only [Category.id_comp] using hPull'.paste_horiz hPull

/-- A comparison morphism over the base involution automatically gives
the original action on the marked open and squares to the identity. -/
theorem comparison_is_involution_on_marked_modification {U W Y : Scheme}
    (i : U ⟶ Y) (s : U ⟶ U) (t : Y ⟶ Y) (v : U ⟶ W) (π : W ⟶ Y) (d : W ⟶ W)
    [IsReduced W] [IsDominant v] [IsSeparated π]
    (hi : IsPullback (𝟙 U) v i π) (hs : s ≫ s = 𝟙 _) (ht : t ≫ t = 𝟙 _)
    (hMark : i ≫ t = s ≫ i) (hOver : d ≫ π = π ≫ t) :
    v ≫ d = s ≫ v ∧ d ≫ d = 𝟙 _ := by
  have hv : v ≫ π = i := hi.w.symm.trans (Category.id_comp _)
  have e : s ≫ i = (v ≫ d) ≫ π := by rw [Category.assoc,hOver,← Category.assoc,hv,hMark]
  let l := hi.lift s (v ≫ d) e
  have hl : l = s := (Category.comp_id l).symm.trans (hi.lift_fst _ _ _)
  have hRestrict : v ≫ d = s ≫ v :=
    (hi.lift_snd _ _ _).symm.trans (congrArg (fun a => a ≫ v) hl)
  refine ⟨hRestrict,?_⟩
  have hComp : (d ≫ d) ≫ π = 𝟙 W ≫ π := by
    rw [Category.assoc,hOver,← Category.assoc,hOver,Category.assoc,ht,Category.comp_id,Category.id_comp]
  apply ext_of_isDominant_of_isSeparated π hComp v
  rw [← Category.assoc,hRestrict,Category.assoc,hRestrict,← Category.assoc,hs,
    Category.id_comp,Category.comp_id]

#print axioms equivariantProjectiveLogResolutionForInvolution_of_projectivePairs
#print axioms comparison_is_involution_on_marked_modification

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
