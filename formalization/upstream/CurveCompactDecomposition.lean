import MumfordUpstream.CurveParabolicLerayShift

/-! # The truncation retraction supplied by a direct-image decomposition -/

namespace MumfordUpstream.CurveCompactDecomposition

open CategoryTheory Limits Pretriangulated

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- An ordinary two-part decomposition with complementary degree bounds
gives a retraction of the canonical lower truncation. For a projective
map to a curve, the lower and upper ordinary-degree summands of the
decomposition supply the two objects in this statement. -/
theorem exists_truncation_retraction_of_biprod {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] (q : ℤ) {P L R : DerivedCategory.Plus C}
    [L.IsLE q] [R.IsGE (q + 1)] (e : P ≅ L ⊞ R) :
    let t := DerivedCategory.Plus.TStructure.t (C := C)
    ∃ r : P ⟶ (t.truncLE q).obj P, (t.truncLEι q).app P ≫ r = 𝟙 _ := by
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let i : (t.truncLE q).obj P ⟶ P := (t.truncLEι q).app P
  let l : L ⟶ P := biprod.inl ≫ e.inv
  let p : P ⟶ L := e.hom ≫ biprod.fst
  let s : L ⟶ (t.truncLE q).obj P := t.liftTruncLE l q
  have hs : s ≫ i = l := t.liftTruncLE_ι _ _
  have hz : i ≫ e.hom ≫ biprod.snd = 0 :=
    t.zero_of_isLE_of_isGE _ q (q + 1) (by omega) inferInstance inferInstance
  have h : i ≫ e.hom ≫ biprod.fst ≫ biprod.inl = i ≫ e.hom := by
    apply biprod.hom_ext
    · simp only [Category.assoc, biprod.inl_fst, Category.comp_id]
    · simp only [Category.assoc, biprod.inl_snd, comp_zero, hz]
  refine ⟨p ≫ s, ?_⟩
  apply t.to_truncLE_obj_ext
  change (i ≫ p ≫ s) ≫ i = 𝟙 _ ≫ i
  rw [Category.id_comp, Category.assoc, Category.assoc, hs]
  change i ≫ (e.hom ≫ biprod.fst) ≫ biprod.inl ≫ e.inv = i
  calc
    _ = (i ≫ e.hom ≫ biprod.fst ≫ biprod.inl) ≫ e.inv := by simp only [Category.assoc]
    _ = i := by rw [h, Category.assoc, e.hom_inv_id, Category.comp_id]

#print axioms exists_truncation_retraction_of_biprod

end

end MumfordUpstream.CurveCompactDecomposition
