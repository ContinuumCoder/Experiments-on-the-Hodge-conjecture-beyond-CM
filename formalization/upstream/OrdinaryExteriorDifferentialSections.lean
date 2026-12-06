import MumfordUpstream.AlgebraicExteriorModuleSheaf
import Mumford.CubicNativeExteriorDerivative
import OAI.AlgebraicGeometry.Comparison.Betti.Exterior.ModuleForgetNormalization

/-! On the actual exterior sheaves, the original algebraic de Rham
differential differentiates the native exterior coefficient. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3300000

variable (Z : Over complexBase)

attribute [local instance] sectionAlgebra

private abbrev Sh := SheafOfModules.toSheaf Z.left.ringCatSheaf
private abbrev J := Opens.grothendieckTopology Z.left
private abbrev F := sheafCompose (J Z) (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})
private abbrev Ω (q : ℕ) := exteriorModuleSheaf Z q
private abbrev P (q : ℕ) := exteriorModulePresheaf Z q
private abbrev C := algebraicDeRhamSheafComplex Z
private abbrev e (q : ℕ) := Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso Z q
private abbrev adj := PresheafOfModules.sheafificationAdjunction (𝟙 Z.left.ringCatSheaf.obj)

/-- The ordinary exterior differential, transported from the
original sheafified algebraic de Rham complex. -/
def ordinaryExteriorDifferential (q : ℕ) : (Sh Z).obj (Ω Z q) ⟶ (Sh Z).obj (Ω Z (q+1)) :=
  (e Z q).hom ≫ (F Z).map ((C Z).d q (q+1)) ≫ (e Z (q+1)).inv

private theorem forgetExteriorUnit (q : ℕ) (U : Z.left.Opensᵒᵖ) (w : exteriorForms Z q U) :
    (e Z q).hom.hom.app U (((adj Z).unit.app (P Z q)).app U w) =
      (toSheafify (J Z) (formPresheaf Z q)).app U ((Exterior.Forms.exteriorFormPresheafIso Z q).inv.app U w) := by
  have h := Exterior.ModuleForgetNormalization.exteriorFormsModuleSheafForgetIso_unit Z q
  exact congrArg (fun n => n.app U w) h

/-- The actual differential on a section coming from a regular
exterior coefficient is the native coefficient differential. -/
theorem ordinaryExteriorDifferential_native (q : ℕ) (U : Z.left.Opensᵒᵖ)
    (w : exteriorForms Z q U) :
    (ordinaryExteriorDifferential Z q).hom.app U (((adj Z).unit.app (P Z q)).app U w) =
      ((adj Z).unit.app (P Z (q+1))).app U (nativeExteriorDerivative (sectionRing Z U) q w) := by
  let u := (Exterior.Forms.exteriorFormPresheafIso Z q).inv.app U w
  let v := nativeExteriorDerivative (sectionRing Z U) q w
  let a := (toSheafify (J Z) (formPresheaf Z q)).app U u
  let b := (toSheafify (J Z) (formPresheaf Z (q+1))).app U
    ((Exterior.Forms.exteriorFormPresheafIso Z (q+1)).inv.app U v)
  have he₀ := forgetExteriorUnit Z q U w
  have he₁ := forgetExteriorUnit Z (q+1) U v
  change (e Z (q+1)).inv.hom.app U
    (((C Z).d q (q+1)).hom.app U ((e Z q).hom.hom.app U (((adj Z).unit.app (P Z q)).app U w))) = _
  rw [he₀]
  have hd := toSheafify_naturality (J Z) (presheafDifferential Z q)
  have hval := ConcreteCategory.congr_hom (congrArg (fun p => p.app U) hd) u
  have hd' : ((C Z).d q (q+1)).hom.app U a = b := by
    have hDiff : (C Z).d q (q+1) = (presheafToSheaf (J Z) (ModuleCat.{0} ℂ)).map
        (presheafDifferential Z q) := by
      unfold C algebraicDeRhamSheafComplex
      rw [Functor.mapHomologicalComplex_obj_d, deRhamPresheafComplex_d]
    rw [hDiff]
    change (toSheafify (J Z) (formPresheaf Z (q+1))).app U
      ((presheafDifferential Z q).app U u) =
      ((presheafToSheaf (J Z) (ModuleCat.{0} ℂ)).map (presheafDifferential Z q)).hom.app U a at hval
    refine hval.symm.trans ?_
    apply congrArg ((toSheafify (J Z) (formPresheaf Z (q+1))).app U)
    let A := sectionRing Z U
    have hu : u = (Exterior.Forms.exteriorFormsEquiv A q).symm w := rfl
    have hv : ((Exterior.Forms.exteriorFormPresheafIso Z (q+1)).inv.app U) v =
        (Exterior.Forms.exteriorFormsEquiv A (q+1)).symm v := rfl
    rw [hv]
    change (Algebraic.Forms.algebraicDeRhamComplex A).d q (q+1) u =
      (Exterior.Forms.exteriorFormsEquiv A (q+1)).symm v
    rw [Algebraic.Forms.algebraicDeRhamComplex_d, hu]
    exact ((Exterior.Forms.exteriorFormsEquiv A (q+1)).symm_apply_apply _).symm
  change (e Z (q+1)).inv.hom.app U (((C Z).d q (q+1)).hom.app U a) = _
  have hfix : (e Z (q+1)).hom.hom.app U (((adj Z).unit.app (P Z (q+1))).app U v) = b :=
    he₁
  exact (congrArg ((e Z (q+1)).inv.hom.app U) (hd'.trans hfix.symm)).trans
    (congrArg (fun k => k.hom.app U (((adj Z).unit.app (P Z (q+1))).app U v)) (e Z (q+1)).hom_inv_id)

#print axioms ordinaryExteriorDifferential_native

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
