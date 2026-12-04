import MumfordUpstream.RationalDerivedGlobalRectangle

/-! # The genuine deck action on the derived global sections of a direct image -/

namespace MumfordUpstream.RationalDerivedGlobalImageDeck

open CategoryTheory TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open MumfordUpstream.RationalDerivedGlobalRectangle

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000

private abbrev M := ModuleCat.{0} ℚ
private abbrev S := RationalSheaves
private abbrev G := derivedRationalGlobalSections
private abbrev I := @derivedRationalPushforward

local instance sheafDerived (X : TopCat.{0}) : HasDerivedCategory (S X) := HasDerivedCategory.standard _
local instance moduleDerived : HasDerivedCategory M := HasDerivedCategory.standard _

/-- The genuine global action after a closed direct image agrees with the
original geometric action on the source's derived global sections. -/
theorem rationalDerivedSectionsImageIso_geometricAction
    {X Y : TopCat.{0}} (f : X ⟶ Y) (e : X ≅ X) (g : Y ≅ Y) (h : f ≫ g.hom = e.hom ≫ f)
    (A : DerivedCategory.Plus (S X)) (δ : (I e.hom).obj A ⟶ A) :
    let a := (derivedRationalGlobalSectionsPushforwardIso g).inv.app ((I f).obj A)
    let b := (derivedRationalPushforwardSquareIso f f e g h).hom.app A ≫ (I f).map δ
    let c := (derivedRationalGlobalSectionsPushforwardIso e).inv.app A
    let θ := (rationalDerivedSectionsImageIso f).hom.app A
    a ≫ (G Y).map b ≫ θ = θ ≫ c ≫ (G X).map δ := by
  let R := I f
  let a := (derivedRationalGlobalSectionsPushforwardIso g).app (R.obj A)
  let c := (derivedRationalGlobalSectionsPushforwardIso e).app A
  let θ := (rationalDerivedSectionsImageIso f).hom
  let b := (derivedRationalPushforwardSquareIso f f e g h).hom.app A
  let T := G Y
  let U := G X
  have h₁ : a.hom ≫ θ.app A = T.map b ≫ θ.app ((I e.hom).obj A) ≫ c.hom :=
    rationalDerivedSectionsImageIso_deck f e g h A
  have h₂ : T.map b ≫ θ.app ((I e.hom).obj A) = a.hom ≫ θ.app A ≫ c.inv := by
    apply (cancel_mono c.hom).mp
    simpa only [Category.assoc, c.inv_hom_id, Category.comp_id] using h₁.symm
  have h₃ : T.map (R.map δ) ≫ θ.app A = θ.app ((I e.hom).obj A) ≫ U.map δ := θ.naturality δ
  change a.inv ≫ T.map (b ≫ R.map δ) ≫ θ.app A = θ.app A ≫ c.inv ≫ U.map δ
  calc
    _ = a.inv ≫ T.map b ≫ (T.map (R.map δ) ≫ θ.app A) := by rw [T.map_comp]; simp only [Category.assoc]
    _ = a.inv ≫ (T.map b ≫ θ.app ((I e.hom).obj A)) ≫ U.map δ := by rw [h₃]; simp only [Category.assoc]
    _ = _ := by rw [h₂]; simp only [Category.assoc, a.inv_hom_id_assoc]

#print axioms rationalDerivedSectionsImageIso_geometricAction

end

end MumfordUpstream.RationalDerivedGlobalImageDeck
