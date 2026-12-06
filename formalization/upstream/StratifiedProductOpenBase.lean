import MumfordUpstream.StratifiedMarkedProductChart

/-! A product chart on an open part of the base is also a chart of
the original map, with the same marked subspace and fibres. -/

namespace MumfordUpstream.StratifiedProductFiber

open CategoryTheory Set Topology TopologicalSpace
open Mumford.FiberBettiStalk

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {X S : TopCat.{0}} (f : X ⟶ S) (B : Opens S)

def openBaseProjection : TopCat.of ↥(f ⁻¹' (B : Set S)) ⟶ TopCat.of B :=
  TopCat.ofHom ⟨fun x => ⟨f x.val,x.property⟩,(f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

abbrev openBaseImage (V : Opens (TopCat.of B)) : Opens S :=
  ⟨Subtype.val '' (V : Set B), B.isOpen.isOpenEmbedding_subtypeVal.isOpenMap V V.isOpen⟩

private def openBaseHomeomorph (V : Opens (TopCat.of B)) : V ≃ₜ openBaseImage B V := by
  let g : V → S := fun x => x.val.val
  have hg : IsEmbedding g := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have h : range g = (openBaseImage B V : Set S) := by
    ext x
    exact ⟨fun ⟨y,hy⟩ => ⟨y.val,y.property,hy⟩,fun ⟨y,hy,h⟩ => ⟨⟨y,hy⟩,h⟩⟩
  exact hg.toHomeomorph.trans (Homeomorph.setCongr h)

private def openBaseFibreHomeomorph (s : B) :
    fiberSpace (openBaseProjection f B) s ≃ₜ fiberSpace f s.val where
  toFun x := ⟨x.val.val,congrArg Subtype.val x.property⟩
  invFun x := by
    have h : f x.val ∈ B := (show f x.val = s.val from x.property).symm ▸ s.property
    exact ⟨⟨x.val,h⟩,Subtype.ext x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private def openBaseTotalHomeomorph (V : Opens (TopCat.of B)) :
    ↥(openBaseProjection f B ⁻¹' (V : Set B)) ≃ₜ ↥(f ⁻¹' (openBaseImage B V : Set S)) where
  toFun x := ⟨x.val.val,⟨openBaseProjection f B x.val,x.property,rfl⟩⟩
  invFun x := by
    have hxB : f x.val ∈ B := by
      obtain ⟨s,_,h⟩ := x.property
      exact h ▸ s.property
    have hxV : openBaseProjection f B ⟨x.val,hxB⟩ ∈ V := by
      obtain ⟨s,hs,h⟩ := x.property
      exact (show s = openBaseProjection f B ⟨x.val,hxB⟩ from Subtype.ext h) ▸ hs
    exact ⟨⟨x.val,hxB⟩,hxV⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv x := by apply Subtype.ext; rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

def StratifiedProductChart.extendOpenBase {s : B} {V : Opens (TopCat.of B)} {R : Set X}
    (C : StratifiedProductChart (openBaseProjection f B) (Subtype.val ⁻¹' R) s V) :
    StratifiedProductChart f R s.val (openBaseImage B V) where
  homeomorph :=
    ((openBaseHomeomorph B V).symm.prodCongr (openBaseFibreHomeomorph f B s).symm).trans
      (C.homeomorph.trans (openBaseTotalHomeomorph f B V))
  projection := fun y => by
    let q := ((openBaseHomeomorph B V).symm y.1,(openBaseFibreHomeomorph f B s).symm y.2)
    have hq : (q.1.val : S) = y.1.val := by
      exact congrArg Subtype.val ((openBaseHomeomorph B V).apply_symm_apply y.1)
    change f (C.homeomorph q).val.val = y.1.val
    exact (congrArg Subtype.val (C.projection q)).trans hq
  regular := fun y => by
    let q := ((openBaseHomeomorph B V).symm y.1,(openBaseFibreHomeomorph f B s).symm y.2)
    change (C.homeomorph q).val.val ∈ R ↔ q.2.val.val ∈ R
    exact C.regular q

theorem contractibleSpace_openBaseImage (V : Opens (TopCat.of B)) [ContractibleSpace V] :
    ContractibleSpace (openBaseImage B V) := (openBaseHomeomorph B V).symm.contractibleSpace

def StratifiedProductChart.restrictOpenBase {s : B} {T : Opens S} {R : Set X}
    (C : StratifiedProductChart f R s.val T) (hT : T ≤ B) :
    StratifiedProductChart (openBaseProjection f B) (Subtype.val ⁻¹' R) s
      ((Opens.map B.inclusion').obj T) := by
  let V := (Opens.map B.inclusion').obj T
  have hSet : (openBaseImage B V : Set S) = T := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x,hT hx⟩,hx,rfl⟩
  let eB := (openBaseHomeomorph B V).trans (Homeomorph.setCongr hSet)
  let eF := openBaseFibreHomeomorph f B s
  let eT := (openBaseTotalHomeomorph f B V).trans
    (Homeomorph.setCongr (congrArg (f ⁻¹' ·) hSet))
  refine ⟨(eB.prodCongr eF).trans (C.homeomorph.trans eT.symm),?_,?_⟩
  · intro z
    let p := (eB z.1,eF z.2)
    let q := eT.symm (C.homeomorph p)
    apply Subtype.ext
    have hq : q.val.val = (C.homeomorph p).val :=
      congrArg (fun z : ↥(f ⁻¹' (T : Set S)) => z.val) (eT.apply_symm_apply (C.homeomorph p))
    change f q.val.val = z.1.val.val
    exact (congrArg f hq).trans (C.projection p)
  · intro z
    let p := (eB z.1,eF z.2)
    let q := eT.symm (C.homeomorph p)
    have hq : q.val.val = (C.homeomorph p).val :=
      congrArg (fun z : ↥(f ⁻¹' (T : Set S)) => z.val) (eT.apply_symm_apply (C.homeomorph p))
    change q.val.val ∈ R ↔ z.2.val.val ∈ R
    rw [hq]
    exact C.regular p

#print axioms StratifiedProductChart.extendOpenBase
#print axioms StratifiedProductChart.restrictOpenBase

end
end MumfordUpstream.StratifiedProductFiber
