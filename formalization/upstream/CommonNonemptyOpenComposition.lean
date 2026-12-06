import MumfordUpstream.ProjectiveRationalConnectedness
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Common open models compose through an integral intermediate
scheme, because two nonempty open subschemes there meet. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace
open OAI.AlgebraicGeometry.Foundations.Scheme

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev CS := Over ProjectiveSpace.complexBase

theorem CommonNonemptyOpen.symm {X Y : CS} : CommonNonemptyOpen X Y → CommonNonemptyOpen Y X := by
  rintro ⟨T,hT,i,j,hi,hj⟩
  exact ⟨T,hT,j,i,hj,hi⟩

theorem CommonNonemptyOpen.trans {X Y Z : CS} [IsIntegral Y.left]
    (hX : CommonNonemptyOpen X Y) (hZ : CommonNonemptyOpen Y Z) : CommonNonemptyOpen X Z := by
  obtain ⟨U,hU,i,j,hi,hj⟩ := hX
  obtain ⟨V,hV,k,l,hk,hl⟩ := hZ
  let _ : IsOpenImmersion i.left := hi
  let _ : IsOpenImmersion j.left := hj
  let _ : IsOpenImmersion k.left := hk
  let _ : IsOpenImmersion l.left := hl
  let a := pullback.fst j.left k.left
  let b := pullback.snd j.left k.left
  let W := Over.mk (a ≫ U.hom)
  let u : W ⟶ X := Over.homMk (a ≫ i.left) (by rw [Category.assoc,i.w]; rfl)
  let v : W ⟶ Z := Over.homMk (b ≫ l.left) (by
    change (b ≫ l.left) ≫ Z.hom = a ≫ U.hom
    rw [Category.assoc, l.w, ← k.w, ← Category.assoc, ← pullback.condition, Category.assoc, j.w])
  have hI : IsPreirreducible (univ : Set Y.left) := PreirreducibleSpace.isPreirreducible_univ
  obtain ⟨y,_,hy₁,hy₂⟩ := hI (range j.left) (range k.left)
    j.left.isOpenEmbedding.isOpen_range k.left.isOpenEmbedding.isOpen_range
    (by obtain ⟨x⟩ := hU; exact ⟨_,mem_univ _,mem_range_self x⟩)
    (by obtain ⟨x⟩ := hV; exact ⟨_,mem_univ _,mem_range_self x⟩)
  obtain ⟨x,hx⟩ := hy₁
  have ha : x ∈ range a := by
    rw [Scheme.Pullback.range_fst]
    change j.left x ∈ range k.left
    rwa [hx]
  obtain ⟨w,_⟩ := ha
  exact ⟨W,⟨w⟩,u,v, inferInstanceAs (IsOpenImmersion (a ≫ i.left)),
    inferInstanceAs (IsOpenImmersion (b ≫ l.left))⟩

#print axioms CommonNonemptyOpen.trans

end

end Mumford.Betti
