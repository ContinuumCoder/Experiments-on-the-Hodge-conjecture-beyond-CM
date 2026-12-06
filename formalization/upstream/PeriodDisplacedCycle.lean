import MumfordUpstream.PeriodSquareBoundary

/-! Fixing the vertical sides of a native lifted homotopy preserves
the closed deck difference at every intermediate height. -/

namespace MumfordUpstream

open CategoryTheory Set Mumford.CyclicPeriodField
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

private abbrev S := CyclicPeriodCompactCurve.closedIntervalSquare

def periodSquareSlice {X : TopCat.{0}} (F : C(S,X)) (v : unitInterval) : TopCat.I ⟶ X :=
  horizontalEdge v ≫ TopCat.ofHom F

def reflectedPeriodSquare : C(S,S) :=
  ⟨fun x => ⟨(1-x.val.1,x.val.2),⟨⟨sub_nonneg.mpr x.property.1.2,
    sub_le_self _ x.property.1.1⟩,x.property.2⟩⟩,
    (((continuous_const.sub (continuous_fst.comp continuous_subtype_val))).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

private def periodSquareHeight (v : unitInterval) : C(S,S) :=
  ⟨fun x => ⟨(x.val.1,v.val*x.val.2),⟨x.property.1,⟨
    mul_nonneg v.property.1 x.property.2.1,
    (mul_le_mul_of_nonneg_left x.property.2.2 v.property.1).trans (by simpa using v.property.2)⟩⟩⟩,
    (((continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_const.mul (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩

theorem periodSquareSlice_deckDifference_homology {X : TopCat.{0}}
    (F : C(S,X)) (d : X ⟶ X) (v : unitInterval)
    (hSide : ∀ (s : unitInterval) (e : Bool),
      d (F ⟨((if e then 1 else 0),s.val),⟨by cases e <;> simp,s.property⟩⟩) =
        F ⟨((if e then 1 else 0),s.val),⟨by cases e <;> simp,s.property⟩⟩)
    (h₀ : d (periodSquareSlice F 0 0) = periodSquareSlice F 0 0)
    (h₁ : d (periodSquareSlice F 0 1) = periodSquareSlice F 0 1)
    (h₀' : d (periodSquareSlice F v 0) = periodSquareSlice F v 0)
    (h₁' : d (periodSquareSlice F v 1) = periodSquareSlice F v 1) :
    ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) (periodSquareSlice F 0) d h₀ h₁) =
      ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) (periodSquareSlice F v) d h₀' h₁') := by
  let F₀ := F.comp (periodSquareHeight v)
  let G : C(S,X) := d.hom.comp F₀
  have hSides (e : Bool) : verticalEdge (if e then 1 else 0) ≫ TopCat.ofHom F₀ =
      verticalEdge (if e then 1 else 0) ≫ TopCat.ofHom G := by
    apply TopCat.ext
    intro w
    let s : unitInterval := ⟨v.val*w.down.val,
      ⟨mul_nonneg v.property.1 w.down.property.1,
        (mul_le_mul_of_nonneg_left w.down.property.2 v.property.1).trans (by simpa using v.property.2)⟩⟩
    cases e
    · exact (hSide s false).symm
    · exact (hSide s true).symm
  have hb : horizontalEdge 0 ≫ TopCat.ofHom F₀ = periodSquareSlice F 0 := by
    apply TopCat.ext
    intro w
    apply congrArg F
    apply Subtype.ext
    change (w.down.val,v.val*0) = (w.down.val,0)
    rw [mul_zero]
  have ht : horizontalEdge 1 ≫ TopCat.ofHom F₀ = periodSquareSlice F v := by
    apply TopCat.ext
    intro w
    apply congrArg F
    apply Subtype.ext
    change (w.down.val,v.val*1) = (w.down.val,v.val)
    rw [mul_one]
  have hG (t : unitInterval) : horizontalEdge t ≫ TopCat.ofHom G =
      (horizontalEdge t ≫ TopCat.ofHom F₀) ≫ d := rfl
  have h (u w : TopCat.I ⟶ X)
      (hu : u = periodSquareSlice F 0) (hw : w = periodSquareSlice F v)
      (hu₀ : d (u 0) = u 0) (hu₁ : d (u 1) = u 1)
      (hw₀ : d (w 0) = w 0) (hw₁ : d (w 1) = w 1) :
      ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) u d hu₀ hu₁) =
        ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) w d hw₀ hw₁) →
      ChainRepresentatives.chainClass _ 1
          (periodEdgeDifference (R := ℚ) (periodSquareSlice F 0) d h₀ h₁) =
        ChainRepresentatives.chainClass _ 1
          (periodEdgeDifference (R := ℚ) (periodSquareSlice F v) d h₀' h₁') := by
    subst u
    subst w
    exact id
  exact h _ _ hb ht (hb.symm ▸ h₀) (hb.symm ▸ h₁) (ht.symm ▸ h₀') (ht.symm ▸ h₁')
    (periodSquareDifference_homology F₀ G hSides _ _ _ _)

#print axioms periodSquareSlice_deckDifference_homology

end

end MumfordUpstream
