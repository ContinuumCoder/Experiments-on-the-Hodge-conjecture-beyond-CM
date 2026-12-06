import OAI.AlgebraicGeometry.SheafCohomology.Projective.InvertibleTensorEquivalence
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! The map on dual Cartier lines is characterized by evaluation.
The characterization also applies after restricting to the complement. -/

namespace MumfordUpstream

open CategoryTheory MonoidalCategory BraidedCategory
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {M N J Q : C} (e : M ⊗ N ≅ 𝟙_ C) (ε : J ⊗ Q ≅ 𝟙_ C) (a : M ⟶ J)

private abbrev E := InvertibleTensorEquivalence.tensorLeftEquivalenceOfInverse M N e (β_ N M ≪≫ e)
private abbrev g := (a ▷ Q) ≫ ε.hom

def inverseTensorRawUnit (e : M ⊗ N ≅ 𝟙_ C) (Q : C) : Q ⟶ N ⊗ (M ⊗ Q) :=
  (λ_ Q).inv ≫ ((β_ N M ≪≫ e).inv ▷ Q) ≫ (α_ N M Q).hom

def inverseTensorTranspose : Q ⟶ N :=
  (λ_ Q).inv ≫ (e.inv ▷ Q) ≫ ((a ▷ N) ▷ Q) ≫ ((β_ J N).hom ▷ Q) ≫
    (α_ N J Q).hom ≫ (N ◁ ε.hom) ≫ (ρ_ N).hom

private theorem inverseTensorTranspose_eq :
    inverseTensorTranspose e ε a = (inverseTensorRawUnit e Q ≫ (N ◁ (g ε a))) ≫ (ρ_ N).hom := by
  unfold inverseTensorTranspose inverseTensorRawUnit
  have h₁ : ((a ▷ N) ▷ Q) ≫ ((β_ J N).hom ▷ Q) =
      ((β_ M N).hom ▷ Q) ≫ ((N ◁ a) ▷ Q) := by
    rw [← comp_whiskerRight,← comp_whiskerRight,braiding_naturality_left]
  rw [reassoc_of% h₁,associator_naturality_middle_assoc]
  unfold g
  rw [Iso.trans_inv,comp_whiskerRight,whiskerLeft_comp,
    ← SymmetricCategory.braiding_swap_eq_inv_braiding N M]
  simp only [Category.assoc]

theorem inverseTensorTranspose_evaluation
    (htriangle : (M ◁ inverseTensorRawUnit e Q) ≫ (E e).counit.app (M ⊗ Q) = 𝟙 (M ⊗ Q)) :
    (M ◁ inverseTensorTranspose e ε a) ≫ e.hom = (a ▷ Q) ≫ ε.hom := by
  let j : Q ⟶ N ⊗ (𝟙_ C) := inverseTensorRawUnit e Q ≫ (N ◁ (g ε a))
  let c (X : C) : M ⊗ (N ⊗ X) ⟶ X := (E e).counit.app X
  have hC : (M ◁ (ρ_ N).hom) ≫ e.hom = c (𝟙_ C) := by
    change _ = (α_ M N (𝟙_ C)).inv ≫ (e.hom ▷ (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom
    rw [show (M ◁ (ρ_ N).hom) = (α_ M N (𝟙_ C)).inv ≫ (ρ_ (M ⊗ N)).hom by monoidal]
    rw [Category.assoc,← rightUnitor_naturality]
    congr 2
    monoidal
  refine (congrArg (fun k : Q ⟶ N => (M ◁ k) ≫ e.hom) (inverseTensorTranspose_eq e ε a)).trans ?_
  change (M ◁ (j ≫ (ρ_ N).hom)) ≫ e.hom = _
  rw [whiskerLeft_comp,Category.assoc,hC]
  have h := (E e).counit.naturality (g ε a)
  change (M ◁ (N ◁ (g ε a))) ≫ c (𝟙_ C) = c (M ⊗ Q) ≫ g ε a at h
  change (M ◁ inverseTensorRawUnit e Q) ≫ c (M ⊗ Q) = 𝟙 (M ⊗ Q) at htriangle
  unfold j
  rw [whiskerLeft_comp,Category.assoc,h,← Category.assoc,htriangle,Category.id_comp]

private def inverseTensorLoop : M ⟶ M :=
  (ρ_ M).inv ≫ (M ◁ e.inv) ≫ (M ◁ (β_ M N).hom) ≫ (α_ M N M).inv ≫ (e.hom ▷ M) ≫ (λ_ M).hom

theorem inverseTensorRawUnit_triangle (hβ : (β_ M M).hom = 𝟙 (M ⊗ M)) :
    (M ◁ inverseTensorRawUnit e Q) ≫ (E e).counit.app (M ⊗ Q) = 𝟙 (M ⊗ Q) := by
  have hbraid : (β_ M (M ⊗ N)).hom = (M ◁ (β_ M N).hom) ≫ (α_ M N M).inv := by
    rw [braiding_tensor_right_hom,hβ,id_whiskerRight,Category.id_comp,
      Iso.inv_hom_id_assoc]
  have hloop : inverseTensorLoop e = 𝟙 M := by
    unfold inverseTensorLoop
    rw [← reassoc_of% hbraid,braiding_naturality_right_assoc,braiding_tensorUnit_right]
    simp only [Category.assoc,← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id_assoc]
  calc
    _ = inverseTensorLoop e ▷ Q := by
      change (M ◁ inverseTensorRawUnit e Q) ≫
        (α_ M N (M ⊗ Q)).inv ≫ (e.hom ▷ (M ⊗ Q)) ≫ (λ_ (M ⊗ Q)).hom = _
      unfold inverseTensorRawUnit inverseTensorLoop
      rw [Iso.trans_inv,← SymmetricCategory.braiding_swap_eq_inv_braiding N M]
      monoidal
    _ = _ := by rw [hloop,id_whiskerRight]

#print axioms inverseTensorTranspose_evaluation
#print axioms inverseTensorRawUnit_triangle

end
end MumfordUpstream
