import MumfordUpstream.AlgebraicConormalQuotientOpenRestriction

/-! The intrinsic conormal kernel, including its wedge map, commutes
with restriction to an actual open scheme. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory
open Mumford.Cubic
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.SheafCohomology.Projective.PullbackTensorMonoidal
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

variable (Z : Over complexBase) {E Y E' : Scheme.{0}}
  (c : E ⟶ Z.left) (f : Y ⟶ Z.left) [IsOpenImmersion f]
  (c' : E' ⟶ Y) (u : E' ⟶ E) (H : IsPullback c' u f c)

private abbrev tensorPresheaf (q : ℕ) := PresheafOfModulesOfCommRing.Monoidal.tensorObj
  (conormalIdealPresheaf Z c) (exteriorModulePresheaf Z q)

local instance kernelOpenRestrictScalar (U : Z.left.Opensᵒᵖ) : Algebra ℂ (sectionRing Z U) :=
  specSectionScalarAlgebra Z.hom U.unop

include H in
def conormalTensorPresheafOpenRestrictionIso (q : ℕ) :
    tensorPresheaf (openOverComplex Z f) c' q ≅ (openPresheafModulesRestrict f).obj (tensorPresheaf Z c q) :=
  ((conormalIdealPresheafOpenRestrictionIso Z c f c' u H).symm ⊗ᵢ
      (exteriorModulePresheafOpenRestrictionIso Z f q).symm) ≪≫
    OAI.AlgebraicGeometry.SheafCohomology.Projective.PullbackTensorMonoidal.PresheafOfModules.pushforwardTensorIso
      (F := f.opensFunctor) (R := Z.left.presheaf) (S := Y.presheaf)
      (OAI.AlgebraicGeometry.SheafCohomology.Projective.PullbackTensorMonoidal.Scheme.Modules.restrictRingHom f)
      (conormalIdealPresheaf Z c) (exteriorModulePresheaf Z q)

include H in
theorem conormalWedgePresheafOpenRestriction_comm (q : ℕ) :
    (conormalTensorPresheafOpenRestrictionIso Z c f c' u H q).hom ≫
      (openPresheafModulesRestrict f).map (conormalWedgePresheaf Z c q) ≫
      (conormalQuotientPresheafOpenRestrictionIso Z c f c' u H (q+1)).hom =
    conormalWedgePresheaf (openOverComplex Z f) c' q := by
  ext U : 1
  apply ModuleCat.MonoidalCategory.tensor_ext
    (M₁ := (conormalIdealPresheaf (openOverComplex Z f) c').obj U)
    (M₂ := (exteriorModulePresheaf (openOverComplex Z f) q).obj U)
  intro a w
  let Z₁ := openOverComplex Z f
  let U₀ := op (f ''ᵁ U.unop)
  let A := sectionRing Z U₀
  let B := Γ(Y,U.unop)
  let := specSectionScalarAlgebra (f ≫ Z.hom) U.unop
  change conormalIdeal Z₁ c' U at a
  change exteriorForms Z₁ q U at w
  let I := conormalIdealPresheafOpenRestrictionIso Z c f c' u H
  let W := exteriorModulePresheafOpenRestrictionIso Z f q
  let a₀ : conormalIdeal Z c U₀ := I.inv.app U a
  let w₀ : exteriorForms Z q U₀ := W.inv.app U w
  have ha : I.hom.app U a₀ = a := congrArg (fun h => h.app U a) I.inv_hom_id
  have hw : openExteriorModuleEquiv Z f q U w₀ = w := congrArg (fun h => h.app U w) W.inv_hom_id
  have h := openConormalWedge_apply Z c f c' u H q U a₀ w₀
  simp only [PresheafOfModules.comp_app, ConcreteCategory.comp_apply]
  change openConormalQuotientEquiv Z c f c' u H (q+1) U
      (idealQuotientLogWedge (conormalIdeal Z c U₀) q a₀ w₀) =
    idealQuotientLogWedge (conormalIdeal Z₁ c' U) q a w
  rw [ha, hw] at h
  exact h

include H in
def conormalKernelPresheafOpenRestrictionIso (q : ℕ) :
    (openPresheafModulesRestrict f).obj (kernel (conormalWedgePresheaf Z c q)) ≅
      kernel (conormalWedgePresheaf (openOverComplex Z f) c' q) := by
  let R := openPresheafModulesRestrict f
  let F := conormalWedgePresheaf Z c q
  let G := conormalWedgePresheaf (openOverComplex Z f) c' q
  let a := conormalTensorPresheafOpenRestrictionIso Z c f c' u H q
  let b := conormalQuotientPresheafOpenRestrictionIso Z c f c' u H (q+1)
  refine PreservesKernel.iso R F ≪≫ kernel.mapIso (R.map F) G a.symm b ?_
  have h := congrArg (a.inv ≫ ·) (conormalWedgePresheafOpenRestriction_comm Z c f c' u H q)
  simpa only [a, b, R, F, G, Iso.symm_hom, Iso.inv_hom_id_assoc] using h

include H in
/-- Open restriction of the actual sheafified kernel, with the native
presheaf comparison determining its map on representatives. -/
def conormalKernelSheafOpenRestrictionIso (q : ℕ) :
    (Scheme.Modules.restrictFunctor f).obj
      ((PresheafOfModules.sheafification (𝟙 Z.left.ringCatSheaf.obj)).obj
        (kernel (conormalWedgePresheaf Z c q))) ≅
    (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj
      (kernel (conormalWedgePresheaf (openOverComplex Z f) c' q)) :=
  (restrictModuleSheafificationIso f _).symm ≪≫
    (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).mapIso
      (conormalKernelPresheafOpenRestrictionIso Z c f c' u H q)

#print axioms conormalWedgePresheafOpenRestriction_comm
#print axioms conormalKernelPresheafOpenRestrictionIso
#print axioms conormalKernelSheafOpenRestrictionIso

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
