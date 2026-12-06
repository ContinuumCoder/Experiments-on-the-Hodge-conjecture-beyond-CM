import MumfordUpstream.InvertibleProjectionNormalized

/-! The projection formula transports the tautological section of
an invertible coefficient, including when the section has zeros. -/

namespace MumfordUpstream

open CategoryTheory MonoidalCategory

noncomputable section

universe u₁ v₁ u₂ v₂
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

def tensorWithSection {P : C} (s : 𝟙_ C ⟶ P) (X : C) : X ⟶ P ⊗ X :=
  (λ_ X).inv ≫ s ▷ X

@[reassoc]
theorem projection_tensorWithSection (F : C ⥤ D) [F.Monoidal] (U : D ⥤ C) (a : F ⊣ U)
    {P : C} (s : 𝟙_ C ⟶ P) (B : D) :
    tensorWithSection s (U.obj B) ≫ a.homEquiv (P ⊗ U.obj B) (F.obj P ⊗ B)
        ((Functor.Monoidal.μIso F P (U.obj B)).inv ≫ (F.obj P ◁ a.counit.app B)) =
      U.map (tensorWithSection ((Functor.Monoidal.εIso F).hom ≫ F.map s) B) := by
  let X := U.obj B
  let c : F.obj X ⟶ B := a.counit.app B
  let e := Functor.Monoidal.εIso F
  rw [← a.homEquiv_naturality_left]
  have hc : a.homEquiv X B c = 𝟙 X := by
    apply (a.homEquiv X B).symm.injective
    rw [Equiv.symm_apply_apply,a.homEquiv_counit]
    change c = F.map (𝟙 X) ≫ c
    rw [F.map_id,Category.id_comp]
  let t := tensorWithSection (e.hom ≫ F.map s) B
  rw [← Category.id_comp (U.map t),← hc,← a.homEquiv_naturality_right]
  apply congrArg (a.homEquiv X (F.obj P ⊗ B))
  simp only [tensorWithSection,Functor.map_comp,Category.assoc]
  change F.map (λ_ X).inv ≫ F.map (s ▷ X) ≫ Functor.OplaxMonoidal.δ F P X ≫
      (F.obj P ◁ c) =
    c ≫ (λ_ B).inv ≫ (e.hom ≫ F.map s) ▷ B
  rw [← Functor.OplaxMonoidal.δ_natural_left_assoc F]
  have hu : F.map (λ_ X).inv ≫ Functor.OplaxMonoidal.δ F (𝟙_ C) X =
      (λ_ (F.obj X)).inv ≫ e.hom ▷ F.obj X := by
    apply (cancel_mono (e.inv ▷ F.obj X)).mp
    rw [Category.assoc]
    change F.map (λ_ X).inv ≫ Functor.OplaxMonoidal.δ F (𝟙_ C) X ≫
      Functor.OplaxMonoidal.η F ▷ F.obj X = _
    rw [← Functor.OplaxMonoidal.oplax_left_unitality F X]
    rw [Category.assoc,← comp_whiskerRight,e.hom_inv_id,id_whiskerRight,Category.comp_id]
  rw [reassoc_of% hu]
  rw [← comp_whiskerRight_assoc,← whisker_exchange]
  rw [leftUnitor_inv_naturality_assoc]

#print axioms projection_tensorWithSection

end
end MumfordUpstream
