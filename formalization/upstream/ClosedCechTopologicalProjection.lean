import MumfordUpstream.ComplexSheafComposition
import OAI.AlgebraicGeometry.Comparison.Betti.ConstantPullbackNormalization

/-! Closed Čech projections after pullback to a space over one of the
closed intersections. Their coface identity is purely topological. -/

namespace Mumford.ClosedCechTopologicalProjection

open CategoryTheory Opposite Set TopologicalSpace
open Mumford.ClosedCechLocalSections Mumford.ClosedCechSheafRows Mumford.ClosedCechCoface
open OAI.AlgebraicGeometry.Comparison.Betti.ConstantPullbackNormalization
open OAI.AlgebraicGeometry.Comparison.Betti.TopologicalSheafPullback
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y V : TopCat.{0}} {I : Type} (Z : I → Set X)

abbrev constantsOver (u : Y ⟶ X) := (sheafDirectImage u).obj (locallyConstantSheaf Y)

def openProjection {n : ℕ} (t : Fin n → I) (u : Y ⟶ X)
    (h : ∀ y, u y ∈ intersection Z t) (O : Opens X) :
    C((Opens.map u).obj O,↥((O : Set X) ∩ intersection Z t)) :=
  ⟨fun y => ⟨u y.val,y.property,h y.val⟩,
    (u.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

def projection {n : ℕ} (t : Fin n → I) (u : Y ⟶ X)
    (h : ∀ y, u y ∈ intersection Z t) : rowSheaf Z n ⟶ constantsOver u where
  hom := {
    app := fun O => ModuleCat.ofHom {
      toFun := fun a : Sections Z O.unop n => (a t).comap (openProjection Z t u h O.unop)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    naturality := by
      intro O P k
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      apply LocallyConstant.ext
      intro x
      rfl }

theorem projection_apply {n : ℕ} (t : Fin n → I) (u : Y ⟶ X)
    (h : ∀ y, u y ∈ intersection Z t) (O : (Opens X)ᵒᵖ) (a : Sections Z O.unop n) :
    ((projection Z t u h).hom.app O).hom a = (a t).comap (openProjection Z t u h O.unop) := rfl

def pullbackOver (u : Y ⟶ X) (v : V ⟶ X) (e : V ⟶ Y) (he : e ≫ u = v) :
    constantsOver u ⟶ constantsOver v :=
  (sheafDirectImage u).map (locallyConstantDirectImage e) ≫ eqToHom (congrArg constantsOver he)

theorem projection_coface {m n : ℕ} (g : Fin m → Fin n) (t : Fin n → I)
    (u : Y ⟶ X) (v : V ⟶ X) (e : V ⟶ Y) (he : e ≫ u = v)
    (hu : ∀ y, u y ∈ intersection Z (t ∘ g)) (hv : ∀ z, v z ∈ intersection Z t) :
    projection Z (t ∘ g) u hu ≫ pullbackOver u v e he =
      coface Z g ≫ projection Z t v hv := by
  subst v
  rw [show pullbackOver u (e ≫ u) e rfl = (sheafDirectImage u).map (locallyConstantDirectImage e) by
    simp only [pullbackOver,eqToHom_refl,Category.comp_id]]
  apply Mumford.ComplexSheafComposition.comp_eq_of_apply
  intro O a
  apply LocallyConstant.ext
  intro x
  rfl

#print axioms projection_coface

end
end Mumford.ClosedCechTopologicalProjection
