import MumfordUpstream.RationalOpenGlobalRectangle
import Mumford.DeligneRestrictionNaturality

/-! The full direct-image comparison for two marked compact spaces
induces the geometric homeomorphism comparison on the derived global
sections of their regular open strata. -/

namespace MumfordUpstream.RationalRegularDerivedTransport

open CategoryTheory
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open MumfordUpstream.RationalOpenGlobalRectangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private abbrev S := RationalSheaves
private abbrev G := derivedRationalGlobalSections
private abbrev I := @derivedRationalPushforward

local instance (X : TopCat.{0}) : HasDerivedCategory (S X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _

theorem derivedDirectImageRectangleIso_eq_square {U X V Y : TopCat.{0}}
    (j : U ⟶ X) (k : V ⟶ Y) (u : U ≅ V) (e : X ≅ Y) (comm : j ≫ e.hom = u.hom ≫ k) :
    derivedDirectImageRectangleIso j k u.hom e.hom comm = derivedRationalPushforwardSquareIso j k u e comm := rfl

theorem derivedSections_pushforwardIso_eq_homeomorphism {X Y : TopCat.{0}} (e : X ≅ Y) :
    derivedSections_pushforwardIso e.hom = derivedRationalGlobalSectionsPushforwardIso e := rfl

def regularDerivedSectionsHomeomorphism {U V : TopCat.{0}} (u : U ≅ V) :
    (G U).obj (constantRationalComplex U) ≅ (G V).obj (constantRationalComplex V) :=
  ((derivedRationalGlobalSectionsPushforwardIso u).app (constantRationalComplex U)).symm ≪≫
    (G V).mapIso (derivedRationalPushforwardConstantIso u)

private theorem regularDerivedSections_square {U X V Y : TopCat.{0}}
    (j : U ⟶ X) (k : V ⟶ Y) (u : U ≅ V) (e : X ≅ Y) (comm : j ≫ e.hom = u.hom ≫ k) :
    let A := constantRationalComplex U
    let A' := constantRationalComplex V
    let B := untruncatedDeligneComplex j
    let δ := (derivedRationalPushforwardConstantIso u).hom
    let a := (derivedRationalGlobalSectionsPushforwardIso e).inv.app B
    let b := (derivedRationalPushforwardSquareIso j k u e comm).hom.app A ≫ (I k).map δ
    let θ := (derivedSections_pushforwardIso j).hom.app A
    let ψ := (derivedSections_pushforwardIso k).hom.app A'
    a ≫ (G Y).map b ≫ ψ = θ ≫ (regularDerivedSectionsHomeomorphism u).hom := by
  intro A A' B δ a b θ ψ
  let T := G Y
  let U₀ := G V
  let s := (derivedSections_pushforwardIso k).hom
  let c := (derivedRationalGlobalSectionsPushforwardIso u).app A
  let ae := (derivedRationalGlobalSectionsPushforwardIso e).app B
  let b₀ := (derivedRationalPushforwardSquareIso j k u e comm).hom.app A
  have h₁ : ae.hom ≫ θ = T.map b₀ ≫ s.app ((I u.hom).obj A) ≫ c.hom := by
    have hx := derivedSections_pushforwardIso_rectangle j k u.hom e.hom comm A
    rw [derivedDirectImageRectangleIso_eq_square j k u e comm] at hx
    exact hx
  have h₂ : T.map b₀ ≫ s.app ((I u.hom).obj A) = ae.hom ≫ θ ≫ c.inv := by
    apply (cancel_mono c.hom).mp
    simpa only [Category.assoc, c.inv_hom_id, Category.comp_id] using h₁.symm
  have h₃ : T.map ((I k).map δ) ≫ ψ = s.app ((I u.hom).obj A) ≫ U₀.map δ := s.naturality δ
  change ae.inv ≫ T.map (b₀ ≫ (I k).map δ) ≫ ψ = θ ≫ c.inv ≫ U₀.map δ
  calc
    _ = ae.inv ≫ T.map b₀ ≫ (T.map ((I k).map δ) ≫ ψ) := by rw [T.map_comp]; simp only [Category.assoc]
    _ = ae.inv ≫ (T.map b₀ ≫ s.app ((I u.hom).obj A)) ≫ U₀.map δ := by rw [h₃]; simp only [Category.assoc]
    _ = _ := by rw [h₂]; simp only [Category.assoc, ae.inv_hom_id_assoc]

/-- Removing the direct image from the full regular restriction
identifies its geometric comparison with that on ordinary derived
global sections of the regular open. -/
theorem untruncatedDeligneCohomologyHomeomorphismIso_regular {U X V Y : TopCat.{0}}
    (j : U ⟶ X) (k : V ⟶ Y) (u : U ≅ V) (e : X ≅ Y) (comm : j ≫ e.hom = u.hom ≫ k) (n : ℤ) :
    (untruncatedDeligneCohomologyHomeomorphismIso j k u e comm n).hom ≫
        (hypercohomology_pushforwardIso k n (constantRationalComplex V)).hom =
      (hypercohomology_pushforwardIso j n (constantRationalComplex U)).hom ≫
        (DerivedCategory.Plus.homologyFunctor _ n).map (regularDerivedSectionsHomeomorphism u).hom := by
  let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℚ) n
  change H.map _ ≫ H.map _ = H.map _ ≫ H.map _
  rw [← H.map_comp, ← H.map_comp]
  apply congrArg H.map
  change (((derivedRationalGlobalSectionsPushforwardIso e).inv.app (untruncatedDeligneComplex j)) ≫
    (G Y).map (untruncatedDeligneComplexHomeomorphismIso j k u e comm).hom) ≫
    (derivedSections_pushforwardIso k).hom.app (constantRationalComplex V) = _
  rw [Category.assoc]
  exact regularDerivedSections_square j k u e comm

#print axioms untruncatedDeligneCohomologyHomeomorphismIso_regular

end
end MumfordUpstream.RationalRegularDerivedTransport
