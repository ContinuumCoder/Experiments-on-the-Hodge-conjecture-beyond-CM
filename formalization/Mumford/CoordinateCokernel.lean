import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! # The cokernel of a map with an invertible component

On a projective coordinate chart the corresponding component of the
Euler map is a frame. Subtracting this component gives the cokernel
projection onto the remaining coordinates. -/

namespace Mumford.CoordinateCokernel

open CategoryTheory CategoryTheory.Limits

noncomputable section

variable {C I : Type*} [Category C] [Abelian C] [Finite I]

attribute [local instance] Abelian.hasFiniteBiproducts

variable {A : C} (B : I → C) (f : A ⟶ ⨁ B) (i : I) [IsIso (f ≫ biproduct.π B i)]

private abbrev otherSummands := Subtype.restrict (fun j => j ≠ i) B

def componentRetraction : (⨁ B) ⟶ A := biproduct.π B i ≫ inv (f ≫ biproduct.π B i)

private theorem componentRetraction_section : f ≫ componentRetraction B f i = 𝟙 A := by
  unfold componentRetraction
  rw [← Category.assoc, IsIso.hom_inv_id]

private def removeComponent : (⨁ B) ⟶ (⨁ B) := 𝟙 _ - componentRetraction B f i ≫ f

private theorem removeComponent_π_i : removeComponent B f i ≫ biproduct.π B i = 0 := by
  rw [removeComponent, componentRetraction, Preadditive.sub_comp, Category.id_comp]
  simp only [Category.assoc,
    IsIso.inv_hom_id, Category.comp_id, sub_self]

def quotientProjection : (⨁ B) ⟶ ⨁ otherSummands B i :=
  removeComponent B f i ≫ biproduct.toSubtype B (fun j => j ≠ i)

private abbrev includeOther : (⨁ otherSummands B i) ⟶ ⨁ B :=
  biproduct.fromSubtype B (fun j => j ≠ i)

private theorem quotientProjection_condition : f ≫ quotientProjection B f i = 0 := by
  change f ≫ removeComponent B f i ≫ _ = _
  rw [← Category.assoc, removeComponent, Preadditive.comp_sub, Category.comp_id,
    ← Category.assoc, componentRetraction_section, Category.id_comp, sub_self, zero_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem includeOther_quotientProjection :
    includeOther B i ≫ quotientProjection B f i = 𝟙 _ := by
  classical
  change biproduct.fromSubtype B (fun j => j ≠ i) ≫ (removeComponent B f i ≫ _) = _
  rw [← Category.assoc, removeComponent, Preadditive.comp_sub, Category.comp_id,
    componentRetraction, ← Category.assoc, ← Category.assoc, biproduct.fromSubtype_π,
    dite_eq_right (not_not.mpr rfl), zero_comp, zero_comp, sub_zero]
  exact biproduct.fromSubtype_toSubtype B _

set_option backward.isDefEq.respectTransparency false in
private theorem quotientProjection_includeOther :
    quotientProjection B f i ≫ includeOther B i = removeComponent B f i := by
  classical
  apply biproduct.hom_ext
  intro j
  rw [Category.assoc]
  change (removeComponent B f i ≫ biproduct.toSubtype B (fun j => j ≠ i)) ≫
    biproduct.fromSubtype B (fun j => j ≠ i) ≫ _ = _
  rw [biproduct.fromSubtype_π]
  by_cases h : j ≠ i
  · rw [dite_eq_left h, Category.assoc, biproduct.toSubtype_π]
  · obtain rfl : j = i := not_ne_iff.mp h
    rw [dite_eq_right (not_not.mpr rfl), comp_zero, removeComponent_π_i]

/-- The other summands present the actual cokernel. -/
def cokernelIsoOtherSummands : cokernel f ≅ ⨁ otherSummands B i where
  hom := cokernel.desc f (quotientProjection B f i) (quotientProjection_condition B f i)
  inv := includeOther B i ≫ cokernel.π f
  hom_inv_id := by
    apply (cancel_epi (cokernel.π f)).mp
    rw [Category.comp_id, ← Category.assoc, cokernel.π_desc, ← Category.assoc, quotientProjection_includeOther,
      removeComponent, Preadditive.sub_comp, Category.id_comp, Category.assoc, cokernel.condition, comp_zero, sub_zero]
  inv_hom_id := by
    rw [Category.assoc, cokernel.π_desc, includeOther_quotientProjection]

set_option backward.isDefEq.respectTransparency false in
theorem cokernelIsoOtherSummands_projection (j : {j : I // j ≠ i}) :
    cokernel.π f ≫ (cokernelIsoOtherSummands B f i).hom ≫ biproduct.π (otherSummands B i) j =
      biproduct.π B j - componentRetraction B f i ≫ f ≫ biproduct.π B j := by
  rw [← Category.assoc, cokernelIsoOtherSummands, cokernel.π_desc, quotientProjection,
    Category.assoc, biproduct.toSubtype_π, removeComponent, Preadditive.sub_comp,
    Category.id_comp, Category.assoc]

theorem cokernel_desc_isIso_of_otherSummands {N : C} (g : (⨁ B) ⟶ N) (hg : f ≫ g = 0)
    (hOther : IsIso (biproduct.fromSubtype B (fun j => j ≠ i) ≫ g)) : IsIso (cokernel.desc f g hg) := by
  let e := cokernelIsoOtherSummands B f i
  have h : e.inv ≫ cokernel.desc f g hg = biproduct.fromSubtype B (fun j => j ≠ i) ≫ g := by
    change (biproduct.fromSubtype B (fun j => j ≠ i) ≫ cokernel.π f) ≫ cokernel.desc f g hg = _
    rw [Category.assoc, cokernel.π_desc]
  let : IsIso (e.inv ≫ cokernel.desc f g hg) := h.symm ▸ hOther
  exact IsIso.of_isIso_comp_left e.inv _

#print axioms cokernelIsoOtherSummands_projection
#print axioms cokernel_desc_isIso_of_otherSummands

end

end Mumford.CoordinateCokernel
