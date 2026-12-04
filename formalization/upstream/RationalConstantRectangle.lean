import Mumford.DeligneIntersectionNaturality
import Mumford.DerivedOpenSupport

/-! # The geometric constant-sheaf map in a commuting square -/

namespace MumfordUpstream.RationalConstantRectangle

open CategoryTheory TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

/-- A commuting square of continuous maps gives the canonical comparison
of the two composites of rational sheaf direct images. -/
def rationalPushforwardRectangleIso {U X V Y : TopCat.{0}}
    (j : U ⟶ X) (k : V ⟶ Y) (u : U ⟶ V) (e : X ⟶ Y)
    (h : j ≫ e = u ≫ k) :
    rationalSheafPushforward j ⋙ rationalSheafPushforward e ≅
      rationalSheafPushforward u ⋙ rationalSheafPushforward k :=
  rationalSheafPushforwardCompIso j e ≪≫ eqToIso (congrArg rationalSheafPushforward h) ≪≫
    (rationalSheafPushforwardCompIso u k).symm

private theorem constantRestriction_cast {U X : TopCat.{0}} {f g : U ⟶ X} (h : f = g) :
    constantSheafRestriction f ≫ (eqToHom (congrArg rationalSheafPushforward h)).app
      (constantRationalSheaf U) = constantSheafRestriction g := by
  subst g
  change constantSheafRestriction f ≫ 𝟙 _ = constantSheafRestriction f
  exact Category.comp_id _

private theorem constantRestriction_comp {U X Y : TopCat.{0}} (f : U ⟶ X) (g : X ⟶ Y) :
    constantSheafRestriction g ≫ (rationalSheafPushforward g).map (constantSheafRestriction f) =
      constantSheafRestriction (f ≫ g) := by
  have h := rationalConstantSheafMap_comp f g
  change constantSheafRestriction g ≫ (rationalSheafPushforward g).map (constantSheafRestriction f) ≫ 𝟙 _ =
    constantSheafRestriction (f ≫ g) at h
  exact (congrArg (constantSheafRestriction g ≫ ·) (Category.comp_id _).symm).trans h

/-- The actual constant maps and the canonical comparison for a topological
rectangle commute as morphisms of rational sheaves. -/
theorem rationalConstantRestriction_rectangle {U X V Y : TopCat.{0}}
    (j : U ⟶ X) (k : V ⟶ Y) (u : U ⟶ V) (e : X ⟶ Y)
    (h : j ≫ e = u ≫ k) :
    constantSheafRestriction e ≫ (rationalSheafPushforward e).map (constantSheafRestriction j) ≫
      (rationalPushforwardRectangleIso j k u e h).hom.app (constantRationalSheaf U) =
    constantSheafRestriction k ≫ (rationalSheafPushforward k).map (constantSheafRestriction u) := by
  let a := constantSheafRestriction e
  let b := (rationalSheafPushforward e).map (constantSheafRestriction j)
  let c := (eqToHom (congrArg rationalSheafPushforward h)).app (constantRationalSheaf U)
  let q := (rationalPushforwardRectangleIso j k u e h).hom.app (constantRationalSheaf U)
  have hq : q = c := by
    change 𝟙 _ ≫ c ≫ 𝟙 _ = c
    rw [Category.comp_id, Category.id_comp]
  change a ≫ b ≫ q = _
  rw [hq, ← Category.assoc]
  exact (congrArg (· ≫ c) (constantRestriction_comp j e)).trans
    ((constantRestriction_cast h).trans (constantRestriction_comp u k).symm)

#print axioms rationalConstantRestriction_rectangle

end

end MumfordUpstream.RationalConstantRectangle
