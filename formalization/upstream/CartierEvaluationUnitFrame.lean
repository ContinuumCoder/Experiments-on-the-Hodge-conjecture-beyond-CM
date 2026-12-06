import MumfordUpstream.InverseCartierTensorTranspose

/-! Evaluation together with the unit frames determines the pole map
on an open where both Cartier ideals are the unit ideal. -/

namespace MumfordUpstream

open CategoryTheory MonoidalCategory
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

theorem inverseTensorMap_eq_unitFrames {M N J Q : C} (e : M ⊗ N ≅ 𝟙_ C) (ε : J ⊗ Q ≅ 𝟙_ C)
    (m : M ≅ 𝟙_ C) (n : N ≅ 𝟙_ C) (j : J ≅ 𝟙_ C) (q : Q ≅ 𝟙_ C)
    (a : M ⟶ J) (r : Q ⟶ N)
    (hm : a ≫ j.hom = m.hom)
    (he : e.hom = (m.hom ⊗ₘ n.hom) ≫ (λ_ (𝟙_ C)).hom)
    (hε : ε.hom = (j.hom ⊗ₘ q.hom) ≫ (λ_ (𝟙_ C)).hom)
    (hr : (M ◁ r) ≫ e.hom = (a ▷ Q) ≫ ε.hom) :
    r ≫ n.hom = q.hom := by
  have h₁ : (m.hom ⊗ₘ (r ≫ n.hom)) = (m.hom ⊗ₘ q.hom) := by
    apply (cancel_mono (λ_ (𝟙_ C)).hom).mp
    rw [he,hε,← id_tensorHom,← tensorHom_id]
      at hr
    simpa only [tensorHom_comp_tensorHom_assoc,Category.id_comp,Category.comp_id,hm] using hr
  have h₂ : (𝟙 M ⊗ₘ (r ≫ n.hom)) ≫ (m.hom ⊗ₘ 𝟙 (𝟙_ C)) =
      (𝟙 M ⊗ₘ q.hom) ≫ (m.hom ⊗ₘ 𝟙 (𝟙_ C)) := by
    simpa only [tensorHom_comp_tensorHom,Category.id_comp,Category.comp_id] using h₁
  have h₃ := (cancel_mono (m.hom ⊗ₘ 𝟙 (𝟙_ C))).mp h₂
  let E := InvertibleTensorEquivalence.tensorLeftEquivalenceOfInverse M N e (β_ N M ≪≫ e)
  let : (tensorLeft M).IsEquivalence := E.isEquivalence_functor
  apply (tensorLeft M).map_injective
  change (M ◁ (r ≫ n.hom)) = (M ◁ q.hom)
  simpa only [id_tensorHom] using h₃

#print axioms inverseTensorMap_eq_unitFrames

end
end MumfordUpstream
