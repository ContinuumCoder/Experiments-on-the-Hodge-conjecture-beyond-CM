import MumfordUpstream.CubicAlgebraicDivisorOverlap
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Closed immersions on two open charts glue when their pulled-back kernels agree on the overlap. -/

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits
open MumfordUpstream.CubicAlgebraicDivisorOverlap

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {X W : Scheme.{0}} {U D : Bool → Scheme.{0}}
variable (a : ∀ j, U j ⟶ X) (b : ∀ j, W ⟶ U j) (i : ∀ j, D j ⟶ U j)
variable [∀ j, IsOpenImmersion (a j)] [∀ j, IsOpenImmersion (b j)] [∀ j, IsClosedImmersion (i j)]

private abbrev C (j : Bool) := pullback (i j) (b j)
private abbrev u (j : Bool) : C b i j ⟶ D j := pullback.fst (i j) (b j)
private abbrev v (j : Bool) : C b i j ⟶ W := pullback.snd (i j) (b j)

variable (hK : (v b i false).ker = (v b i true).ker)

private def overlapIso : C b i false ≅ C b i true :=
  closedImmersionsIso_of_sameKernel (v b i false) (v b i true) hK

private def overlapToDivisor (j : Bool) : C b i false ⟶ D j := by
  cases j
  · exact u b i false
  · exact (overlapIso b i hK).hom ≫ u b i true

private instance (j : Bool) : IsOpenImmersion (overlapToDivisor b i hK j) := by
  cases j
  · exact inferInstanceAs (IsOpenImmersion (u b i false))
  · exact inferInstanceAs (IsOpenImmersion ((overlapIso b i hK).hom ≫ u b i true))

private theorem overlapToDivisor_comm (j : Bool) :
    overlapToDivisor b i hK j ≫ i j = v b i false ≫ b j := by
  cases j
  · exact pullback.condition
  · change ((overlapIso b i hK).hom ≫ u b i true) ≫ i true = _
    rw [Category.assoc,pullback.condition,← Category.assoc]
    exact congrArg (· ≫ b true) (closedImmersionsIso_of_sameKernel_hom_inclusion _ _ _)

private def gluedDiagram : WidePushoutShape Bool ⥤ Scheme.{0} :=
  WidePushoutShape.wideSpan (C b i false) D (overlapToDivisor b i hK)

private instance {j k : WidePushoutShape Bool} (f : j ⟶ k) :
    IsOpenImmersion ((gluedDiagram b i hK).map f) := by
  cases f with
  | id j => exact inferInstanceAs (IsOpenImmersion (𝟙 ((gluedDiagram b i hK).obj j)))
  | init j => exact inferInstanceAs (IsOpenImmersion (overlapToDivisor b i hK j))

private abbrev glue := colimit (gluedDiagram b i hK)

private def chartToGlue (j : Bool) : D j ⟶ glue b i hK := colimit.ι (gluedDiagram b i hK) (some j)

private instance (j : Bool) : IsOpenImmersion (chartToGlue b i hK j) :=
  inferInstanceAs (IsOpenImmersion ((Scheme.IsLocallyDirected.openCover (gluedDiagram b i hK)).f (some j)))

private theorem overlapToGlue (j : Bool) :
    overlapToDivisor b i hK j ≫ chartToGlue b i hK j = colimit.ι (gluedDiagram b i hK) none :=
  colimit.w (gluedDiagram b i hK) (WidePushoutShape.Hom.init j)

private theorem chartToGlue_cover (x : glue b i hK) : ∃ j y, chartToGlue b i hK j y = x := by
  obtain ⟨j,y,hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (gluedDiagram b i hK) x
  cases j with
  | none => exact ⟨false,overlapToDivisor b i hK false y,
      (congrArg (fun f => f y) (overlapToGlue b i hK false)).trans hy⟩
  | some j => exact ⟨j,y,hy⟩

variable (c : W ⟶ X) (hComm : ∀ j, b j ≫ a j = c)

private def gluedCocone : Cocone (gluedDiagram b i hK) :=
  WidePushoutShape.mkCocone (v b i false ≫ c) (fun j => i j ≫ a j) (fun j => by
    change overlapToDivisor b i hK j ≫ i j ≫ a j = _
    rw [← Category.assoc,overlapToDivisor_comm,Category.assoc,hComm])

private def glueToBase : glue b i hK ⟶ X := colimit.desc (gluedDiagram b i hK) (gluedCocone a b i hK c hComm)

private theorem glueToBase_comm (j : Bool) :
    chartToGlue b i hK j ≫ glueToBase a b i hK c hComm = i j ≫ a j :=
  colimit.ι_desc (gluedCocone a b i hK c hComm) (some j)

private theorem range_comp_schemeIso {T Z Y : Scheme.{0}} (e : T ≅ Z) (g : Z ⟶ Y) :
    Set.range (e.hom ≫ g) = Set.range g := by
  have hE : Function.Surjective e.hom := fun z => ⟨e.inv z, congrArg (fun f => f z) e.inv_hom_id⟩
  exact hE.range_comp g

private theorem range_overlapToDivisor (j : Bool) : Set.range (overlapToDivisor b i hK j) = Set.range (u b i j) := by
  cases j
  · rfl
  · exact range_comp_schemeIso (overlapIso b i hK) (u b i true)

private theorem overlap_lift (j : Bool) (y : D j) (hy : i j y ∈ Set.range (b j)) :
    ∃ z, overlapToDivisor b i hK j z = y := by
  have hr := (range_overlapToDivisor b i hK j).trans (Scheme.Pullback.range_fst (i j) (b j))
  change y ∈ Set.range (overlapToDivisor b i hK j)
  rw [hr]
  exact hy

variable (hCover : (a false).opensRange ⊔ (a true).opensRange = ⊤)
variable [IsOpenImmersion c]
variable (hInter : c.opensRange = (a false).opensRange ⊓ (a true).opensRange)

include hInter in
private theorem chartToGlue_range (j : Bool) :
    (chartToGlue b i hK j).opensRange = (glueToBase a b i hK c hComm) ⁻¹ᵁ (a j).opensRange := by
  apply le_antisymm
  · rintro _ ⟨y,rfl⟩
    exact ⟨i j y,(congrArg (fun f => f y) (glueToBase_comm a b i hK c hComm j)).symm⟩
  · intro x hx
    obtain ⟨k,y,hy⟩ := chartToGlue_cover b i hK x
    by_cases hj : k = j
    · subst k
      exact ⟨y,hy⟩
    let z := glueToBase a b i hK c hComm x
    have hz : a k (i k y) = z := ((congrArg (fun f => f y) (glueToBase_comm a b i hK c hComm k)).symm).trans
      (congrArg (glueToBase a b i hK c hComm) hy)
    have hjz : z ∈ (a j).opensRange := hx
    have hkz : z ∈ (a k).opensRange := ⟨i k y,hz⟩
    obtain ⟨p,hp⟩ : z ∈ c.opensRange := by
      rw [hInter]
      cases j <;> cases k
      · exact (hj rfl).elim
      · exact ⟨hjz,hkz⟩
      · exact ⟨hkz,hjz⟩
      · exact (hj rfl).elim
    have hb : b k p = i k y := (a k).isOpenEmbedding.injective
      ((congrArg (fun f => f p) (hComm k)).trans (hp.trans hz.symm))
    obtain ⟨w,hw⟩ := overlap_lift b i hK k y ⟨p,hb⟩
    exact ⟨overlapToDivisor b i hK j w,
      (congrArg (fun f => f w) (overlapToGlue b i hK j)).trans
        ((congrArg (fun f => f w) (overlapToGlue b i hK k)).symm.trans
          ((congrArg (chartToGlue b i hK k) hw).trans hy))⟩

include hInter in
private theorem chartToGlue_isPullback (j : Bool) :
    IsPullback (chartToGlue b i hK j) (i j) (glueToBase a b i hK c hComm) (a j) := by
  exact (IsOpenImmersion.isPullback (i j) (chartToGlue b i hK j) (a j)
    (glueToBase a b i hK c hComm) (glueToBase_comm a b i hK c hComm j)
    (chartToGlue_range a b i hK c hComm hInter j).symm).flip

include hK hComm hCover hInter in
/-- The overlap equality is enough to recover a global closed immersion,
with exactly the original closed immersion on each chart. -/
theorem exists_closedImmersion_glued_twoCharts :
    ∃ (Y : Scheme.{0}) (g : Y ⟶ X), IsClosedImmersion g ∧
      ∃ (ι : ∀ j, D j ⟶ Y), ∀ j, IsPullback (ι j) (i j) g (a j) := by
  let g := glueToBase a b i hK c hComm
  refine ⟨glue b i hK,g,?_,chartToGlue b i hK,chartToGlue_isPullback a b i hK c hComm hInter⟩
  let A (j : Bool) := (a j).opensRange
  have hA : (⨆ j, A j) = ⊤ := top_unique (hCover ▸ sup_le (le_iSup A false) (le_iSup A true))
  apply (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion) A hA).mpr
  intro j
  let h := chartToGlue_isPullback a b i hK c hComm hInter j
  let e := h.isoPullback
  have hs : IsClosedImmersion (pullback.snd g (a j)) := by
    have r : pullback.snd g (a j) = e.inv ≫ i j := by rw [← h.isoPullback_hom_snd,Iso.inv_hom_id_assoc]
    rw [r]
    infer_instance
  exact (MorphismProperty.arrow_mk_iso_iff (@IsClosedImmersion)
    (morphismRestrictOpensRange g (a j))).mpr hs

#print axioms exists_closedImmersion_glued_twoCharts

end
end AlgebraicGeometry
