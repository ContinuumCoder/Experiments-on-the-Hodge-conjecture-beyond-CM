import Mumford.CubicIdealQuotientLogWedge
import MumfordUpstream.AlgebraicExteriorModuleSheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal

/-! The conormal wedge on actual structure-ring restrictions. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory KaehlerDifferential
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable (Z : Over complexBase) {E : Scheme} (c : E ⟶ Z.left)

local notation "R" => sectionRing
local instance (U : Z.left.Opensᵒᵖ) : Algebra ℂ (R Z U) :=
  OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport.specSectionScalarAlgebra
    Z.hom U.unop

/-- The actual ideal on an open, given by restriction of its functions to E. -/
abbrev conormalIdeal (U : Z.left.Opensᵒᵖ) : Ideal (R Z U) :=
  RingHom.ker (c.app U.unop).hom

theorem conormalIdeal_restrict {U V : Z.left.Opensᵒᵖ} (f : U ⟶ V) :
    conormalIdeal Z c U ≤ (conormalIdeal Z c V).comap (sectionRestriction Z f).toRingHom := by
  intro r hr
  change c.app V.unop (sectionRestriction Z f r) = 0
  change c.app U.unop r = 0 at hr
  have h := ConcreteCategory.congr_hom (c.naturality f) r
  change c.app V.unop (sectionRestriction Z f r) =
    (E.presheaf.map ((TopologicalSpace.Opens.map c.base).map f.unop).op) (c.app U.unop r) at h
  rw [h, hr, map_zero]

private abbrev C := PresheafOfModulesOfCommRing Z.left.presheaf

def conormalIdealPresheaf : C Z := PresheafOfModulesOfCommRing.mk
  (fun U => ModuleCat.of (R Z U) (conormalIdeal Z c U))
  (fun {U V} f => by
    letI : Module (R Z U) (conormalIdeal Z c V) :=
      Module.compHom _ (sectionRestriction Z f).toRingHom
    let m : conormalIdeal Z c U →ₗ[R Z U] conormalIdeal Z c V := {
      toFun r := ⟨sectionRestriction Z f r.val, conormalIdeal_restrict Z c f r.property⟩
      map_add' x y := Subtype.ext (map_add (sectionRestriction Z f) x.val y.val)
      map_smul' r x := Subtype.ext (map_mul (sectionRestriction Z f) r x.val) }
    exact ModuleCat.ofHom m)
  (fun U => by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (Z.left.presheaf.map_id U) x.val)
  (fun f g => by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (Z.left.presheaf.map_comp f g) x.val)

private abbrev conormalQuotientModule (q : ℕ) (U : Z.left.Opensᵒᵖ) : ModuleCat (R Z U) :=
  ModuleCat.of (R Z U) (idealFormQuotient ℂ (conormalIdeal Z c U) q)

private def conormalQuotientMap (q : ℕ) {U V : Z.left.Opensᵒᵖ} (f : U ⟶ V) :
    conormalQuotientModule Z c q U ⟶
      (ModuleCat.restrictScalars (Z.left.presheaf.map f).hom).obj
        (conormalQuotientModule Z c q V) := by
  letI : Algebra (R Z U) (R Z V) := (sectionRestriction Z f).toRingHom.toAlgebra
  letI : IsScalarTower ℂ (R Z U) (R Z V) :=
    IsScalarTower.of_algebraMap_eq (fun x => ((sectionRestriction Z f).commutes x).symm)
  exact ModuleCat.ofHom (idealFormQuotientRestriction (conormalIdeal Z c U)
    (conormalIdeal Z c V) (conormalIdeal_restrict Z c f) q)

private theorem conormalQuotientMap_mk (q : ℕ) {U V : Z.left.Opensᵒᵖ} (f : U ⟶ V)
    (w : exteriorForms Z q U) :
    conormalQuotientMap Z c q f ((idealFormSubmodule ℂ (conormalIdeal Z c U) q).mkQ w) =
      (idealFormSubmodule ℂ (conormalIdeal Z c V) q).mkQ (sectionCoefficientExterior Z f q w) := by
  rw [sectionCoefficientExterior_eq Z f q]
  rfl

def conormalQuotientPresheaf (q : ℕ) : C Z := PresheafOfModulesOfCommRing.mk
  (conormalQuotientModule Z c q) (conormalQuotientMap Z c q)
  (fun U => by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨w,rfl⟩ := (idealFormSubmodule ℂ (conormalIdeal Z c U) q).mkQ_surjective x
    change conormalQuotientMap Z c q (𝟙 U) ((idealFormSubmodule ℂ (conormalIdeal Z c U) q).mkQ w) = _
    rw [conormalQuotientMap_mk, sectionCoefficientExterior_id]
    rfl)
  (fun {U V W} f g => by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨w,rfl⟩ := (idealFormSubmodule ℂ (conormalIdeal Z c U) q).mkQ_surjective x
    change conormalQuotientMap Z c q (f ≫ g)
        ((idealFormSubmodule ℂ (conormalIdeal Z c U) q).mkQ w) =
      conormalQuotientMap Z c q g
        (conormalQuotientMap Z c q f ((idealFormSubmodule ℂ (conormalIdeal Z c U) q).mkQ w))
    rw [conormalQuotientMap_mk, conormalQuotientMap_mk, conormalQuotientMap_mk,
      sectionCoefficientExterior_comp])

set_option backward.isDefEq.respectTransparency true in
/-- The intrinsic conormal wedge map on the Zariski presheaves. -/
def conormalWedgePresheaf (q : ℕ) :
    PresheafOfModulesOfCommRing.Monoidal.tensorObj (conormalIdealPresheaf Z c)
      (exteriorModulePresheaf Z q) ⟶ conormalQuotientPresheaf Z c (q+1) where
  app U := ModuleCat.ofHom (TensorProduct.lift (idealQuotientLogWedge (conormalIdeal Z c U) q))
  naturality {U V} f := by
    apply ModuleCat.MonoidalCategory.tensor_ext
      (M₁ := (conormalIdealPresheaf Z c).obj U) (M₂ := (exteriorModulePresheaf Z q).obj U)
    intro a w
    change conormalIdeal Z c U at a
    change exteriorForms Z q U at w
    change idealQuotientLogWedge (conormalIdeal Z c V) q
        ⟨sectionRestriction Z f a.val, conormalIdeal_restrict Z c f a.property⟩
        (sectionCoefficientExterior Z f q w) =
      conormalQuotientMap Z c (q+1) f (idealQuotientLogWedge (conormalIdeal Z c U) q a w)
    let A := conormalIdeal Z c U
    let B := conormalIdeal Z c V
    let af : B := ⟨sectionRestriction Z f a.val, conormalIdeal_restrict Z c f a.property⟩
    let : Algebra (R Z U) (R Z V) := (sectionRestriction Z f).toRingHom.toAlgebra
    let : IsScalarTower ℂ (R Z U) (R Z V) :=
      IsScalarTower.of_algebraMap_eq (fun x => ((sectionRestriction Z f).commutes x).symm)
    exact (congrArg (idealQuotientLogWedge B q af) (sectionCoefficientExterior_eq Z f q w)).trans
      (idealQuotientLogWedge_restrict A B (conormalIdeal_restrict Z c f) q a w).symm

#print axioms conormalWedgePresheaf

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
