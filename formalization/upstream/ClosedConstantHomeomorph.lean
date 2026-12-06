import OAI.AlgebraicGeometry.Comparison.Betti.TopologicalSheafPullback
import OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf

/-! A homeomorphism over a fixed ambient space gives the literal
comparison of the corresponding direct images of constant coefficients. -/

namespace Mumford.ClosedConstantHomeomorph

open CategoryTheory Opposite TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti.TopologicalSheafPullback
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y Z : TopCat.{0}} (f : Y ⟶ X) (g : Z ⟶ X) (e : Y ≃ₜ Z)
    (he : ∀ y, g (e y) = f y)

private abbrev YU (U : Opens X) := (Opens.map f).obj U
private abbrev ZU (U : Opens X) := (Opens.map g).obj U

def openHomeomorph (U : Opens X) : YU f U ≃ₜ ZU g U := by
  have h₁ (y : YU f U) : e y.val ∈ ZU g U := by
    change g (e y.val) ∈ U
    rw [he]
    exact y.property
  have h₂ (z : ZU g U) : e.symm z.val ∈ YU f U := by
    change f (e.symm z.val) ∈ U
    rw [← he,e.apply_symm_apply]
    exact z.property
  exact {
    toFun := fun y => ⟨e y.val,h₁ y⟩
    invFun := fun z => ⟨e.symm z.val,h₂ z⟩
    left_inv := fun y => Subtype.ext (e.symm_apply_apply y.val)
    right_inv := fun z => Subtype.ext (e.apply_symm_apply z.val)
    continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

private def sectionsEquiv (U : Opens X) :
    LocallyConstant (YU f U) ℂ ≃ₗ[ℂ] LocallyConstant (ZU g U) ℂ where
  toFun a := a.comap ⟨(openHomeomorph f g e he U).symm,(openHomeomorph f g e he U).symm.continuous⟩
  invFun a := a.comap ⟨(openHomeomorph f g e he U),(openHomeomorph f g e he U).continuous⟩
  left_inv a := by
    apply LocallyConstant.ext
    intro y
    change a ((openHomeomorph f g e he U).symm ((openHomeomorph f g e he U) y)) = a y
    rw [Homeomorph.symm_apply_apply]
  right_inv a := by
    apply LocallyConstant.ext
    intro z
    change a ((openHomeomorph f g e he U) ((openHomeomorph f g e he U).symm z)) = a z
    rw [Homeomorph.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def directImageIso : (sheafDirectImage f).obj (locallyConstantSheaf Y) ≅
    (sheafDirectImage g).obj (locallyConstantSheaf Z) := by
  apply (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat ℂ)).preimageIso
  refine NatIso.ofComponents (fun U => (sectionsEquiv f g e he U.unop).toModuleIso) ?_
  intro A B m
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply LocallyConstant.ext
  intro x
  rfl

theorem directImageIso_hom_apply (U : Opens X) (a : LocallyConstant (YU f U) ℂ) :
    ((directImageIso f g e he).hom.hom.app (op U)).hom a =
      a.comap ⟨(openHomeomorph f g e he U).symm,(openHomeomorph f g e he U).symm.continuous⟩ := rfl

theorem directImageIso_inv_apply (U : Opens X) (a : LocallyConstant (ZU g U) ℂ) :
    ((directImageIso f g e he).inv.hom.app (op U)).hom a =
      a.comap ⟨(openHomeomorph f g e he U),(openHomeomorph f g e he U).continuous⟩ := rfl

#print axioms directImageIso
#print axioms directImageIso_hom_apply

end
end Mumford.ClosedConstantHomeomorph
