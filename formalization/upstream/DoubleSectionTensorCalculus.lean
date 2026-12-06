import MumfordUpstream.DoubleProjectionSection

/-! Tensoring with the square of a section commutes with maps of
both its coefficient and the input module. -/

namespace MumfordUpstream

open CategoryTheory MonoidalCategory BraidedCategory

noncomputable section

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

theorem tensorDoubleWithSection_right {P : C} (s : 𝟙_ C ⟶ P) (X : C) :
    tensorDoubleWithSection s X = (ρ_ X).inv ≫ (X ◁ ((λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ s))) := by
  rw [tensorDoubleWithSection]
  simp only [tensorWithSection,Category.assoc]
  rw [← leftUnitor_inv_comp_tensorHom_assoc]
  have h := associator_inv_naturality_assoc s s (𝟙 X) (β_ (P ⊗ P) X).hom
  simp only [tensorHom_id] at h
  rw [h,braiding_naturality_left]
  rw [leftUnitor_tensor_inv_assoc,Iso.hom_inv_id_assoc]
  rw [braiding_naturality_left_assoc,leftUnitor_inv_braiding_assoc,← whiskerLeft_comp]

theorem tensorDoubleWithSection_naturality {P Q X Y : C}
    (s : 𝟙_ C ⟶ P) (r : P ⟶ Q) (f : X ⟶ Y) :
    tensorDoubleWithSection s X ≫ (f ⊗ₘ (r ⊗ₘ r)) =
      f ≫ tensorDoubleWithSection (s ≫ r) Y := by
  rw [tensorDoubleWithSection_right,tensorDoubleWithSection_right]
  rw [Category.assoc,← id_tensorHom,tensorHom_comp_tensorHom,Category.id_comp]
  rw [rightUnitor_inv_comp_tensorHom,Category.assoc,tensorHom_comp_tensorHom]

#print axioms tensorDoubleWithSection_right
#print axioms tensorDoubleWithSection_naturality

end
end MumfordUpstream
