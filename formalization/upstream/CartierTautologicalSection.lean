import MumfordUpstream.InverseCartierTensorTranspose

/-! The arrow of inverse lines induced by an ideal square takes the
tautological section to the tautological section. -/

namespace MumfordUpstream

open CategoryTheory MonoidalCategory
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

theorem inverseTensorMap_preserves_section {M N J Q : C}
    (e : M ⊗ N ≅ 𝟙_ C) (ε : J ⊗ Q ≅ 𝟙_ C)
    (a : M ⟶ J) (r : Q ⟶ N) (m : M ⟶ 𝟙_ C) (j : J ⟶ 𝟙_ C)
    (n : 𝟙_ C ⟶ N) (q : 𝟙_ C ⟶ Q)
    (hm : a ≫ j = m)
    (he : (M ◁ n) ≫ e.hom = (ρ_ M).hom ≫ m)
    (hε : (J ◁ q) ≫ ε.hom = (ρ_ J).hom ≫ j)
    (hr : (M ◁ r) ≫ e.hom = (a ▷ Q) ≫ ε.hom) :
    q ≫ r = n := by
  let E := InvertibleTensorEquivalence.tensorLeftEquivalenceOfInverse M N e (β_ N M ≪≫ e)
  let : (tensorLeft M).IsEquivalence := E.isEquivalence_functor
  apply (tensorLeft M).map_injective
  change (M ◁ (q ≫ r)) = (M ◁ n)
  apply (cancel_mono e.hom).mp
  rw [whiskerLeft_comp,Category.assoc,hr]
  rw [whisker_exchange_assoc]
  rw [hε,MonoidalCategory.rightUnitor_naturality_assoc,hm,he]

#print axioms inverseTensorMap_preserves_section

end
end MumfordUpstream
