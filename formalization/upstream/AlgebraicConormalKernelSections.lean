import Mumford.CubicLogConormalTensor
import MumfordUpstream.AlgebraicAffineCartierSections

/-! The pointwise kernel underlying the logarithmic sheafification
recovers the native logarithmic numerator module on a principal open. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open Mumford.Cubic

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable (Z : Over complexBase) {E : Scheme} (c : E ⟶ Z.left)

local instance (U : Z.left.Opensᵒᵖ) : Algebra ℂ (sectionRing Z U) :=
  specSectionScalarAlgebra Z.hom U.unop

abbrev conormalKernelAt (q : ℕ) (U : Z.left.Opensᵒᵖ) :=
  ↥((kernel (conormalWedgePresheaf Z c q)).obj U)

instance conormalKernelAt_moduleComplex (q : ℕ) (U : Z.left.Opensᵒᵖ) :
    Module ℂ (conormalKernelAt Z c q U) :=
  Module.compHom _ (algebraMap ℂ (sectionRing Z U))

instance conormalKernelAt_scalarTower (q : ℕ) (U : Z.left.Opensᵒᵖ) :
    IsScalarTower ℂ (sectionRing Z U) (conormalKernelAt Z c q U) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

/-- The conormal presheaf kernel evaluated at a regular principal open
is canonically the module of logarithmic numerators in that equation. -/
def conormalKernelSectionEquiv (q : ℕ) (U : Z.left.Opensᵒᵖ) (t : sectionRing Z U)
    (hU : conormalIdeal Z c U = Ideal.span {t}) (ht : IsRegular t) :
    logNumeratorLattice (K := ℂ) q t ≃ₗ[sectionRing Z U]
      conormalKernelAt Z c q U := by
  let F := PresheafOfModules.evaluation (R := Z.left.ringCatSheaf.obj) U
  let f := conormalWedgePresheaf Z c q
  let e := PreservesKernel.iso F f ≪≫ ModuleCat.kernelIsoKer (F.map f)
  exact (principalConormalTensorKernelEquiv (conormalIdeal Z c U) q t hU ht).trans e.toLinearEquiv.symm

theorem conormalPresheafKernel_inclusion_injective (q : ℕ) (U : Z.left.Opensᵒᵖ) :
    Function.Injective ((kernel.ι (conormalWedgePresheaf Z c q)).app U) := by
  let F := PresheafOfModules.evaluation (R := Z.left.ringCatSheaf.obj) U
  let f := conormalWedgePresheaf Z c q
  let e₁ := PreservesKernel.iso F f
  let e₂ := ModuleCat.kernelIsoKer (F.map f)
  have h₁ : e₁.hom ≫ kernel.ι (F.map f) = F.map (kernel.ι f) := by
    rw [PreservesKernel.iso_hom]
    exact kernelComparison_comp_ι _ _
  have h₂ := ModuleCat.kernelIsoKer_hom_ker_subtype (F.map f)
  have h : (e₁ ≪≫ e₂).hom ≫ ModuleCat.ofHom (F.map f).hom.ker.subtype = F.map (kernel.ι f) := by
    change (e₁.hom ≫ e₂.hom) ≫ _ = _
    rw [Category.assoc, h₂, h₁]
  change Function.Injective (F.map (kernel.ι f))
  rw [← h]
  exact Subtype.val_injective.comp (e₁ ≪≫ e₂).toLinearEquiv.injective

/-- The principal chart identification puts the numerator in the
actual kernel inclusion as the tensor of the equation and the form. -/
theorem conormalKernelSectionEquiv_inclusion (q : ℕ) (U : Z.left.Opensᵒᵖ)
    (t : sectionRing Z U) (hU : conormalIdeal Z c U = Ideal.span {t}) (ht : IsRegular t)
    (w : logNumeratorLattice (K := ℂ) q t) :
    (kernel.ι (conormalWedgePresheaf Z c q)).app U (conormalKernelSectionEquiv Z c q U t hU ht w) =
      principalConormalTensorFrame (conormalIdeal Z c U) q t hU ht w.val := by
  let F := PresheafOfModules.evaluation (R := Z.left.ringCatSheaf.obj) U
  let f := conormalWedgePresheaf Z c q
  let e₁ := PreservesKernel.iso F f
  let e₂ := ModuleCat.kernelIsoKer (F.map f)
  have h₁ : e₁.hom ≫ kernel.ι (F.map f) = F.map (kernel.ι f) := by
    rw [PreservesKernel.iso_hom]
    exact kernelComparison_comp_ι _ _
  have h₂ := ModuleCat.kernelIsoKer_hom_ker_subtype (F.map f)
  have h : (e₁ ≪≫ e₂).hom ≫ ModuleCat.ofHom (F.map f).hom.ker.subtype = F.map (kernel.ι f) := by
    change (e₁.hom ≫ e₂.hom) ≫ _ = _
    rw [Category.assoc, h₂, h₁]
  let x := conormalKernelSectionEquiv Z c q U t hU ht w
  have hx := ConcreteCategory.congr_hom h x
  change ((e₁ ≪≫ e₂).toLinearEquiv x).val = _ at hx
  have hEx : (e₁ ≪≫ e₂).toLinearEquiv x =
      principalConormalTensorKernelEquiv (conormalIdeal Z c U) q t hU ht w :=
    (e₁ ≪≫ e₂).toLinearEquiv.apply_symm_apply _
  rw [hEx] at hx
  exact hx.symm

variable (A : Type) [CommRing A] [Algebra ℂ A]

/-- For the actual affine scheme of a coordinate ring, the native
conormal kernel on the entire chart recovers the original ring formula. -/
def affineConormalKernelTopEquiv (q : ℕ) (t : A) (ht : IsRegular t) :
    (logNumeratorLattice (K := ℂ) q t).restrictScalars ℂ ≃ₗ[ℂ]
      conormalKernelAt (affineComplexScheme A) (affineDivisorSchemeInclusion A t) q (op ⊤) := by
  let Z := affineComplexScheme A
  let c := affineDivisorSchemeInclusion A t
  have hreg : IsRegular (affineTopEquation A t) :=
    OAI.AlgebraicGeometry.Divisors.LineBundles.RegularRingEquiv.BundleCycles.regular_ringEquiv
      (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm t ht
  let e := conormalKernelSectionEquiv Z c q (op ⊤) (affineTopEquation A t)
    (affineTopConormalIdeal_principal A t) hreg
  let eℂ : (logNumeratorLattice (K := ℂ) q (affineTopEquation A t)).restrictScalars ℂ ≃ₗ[ℂ]
      conormalKernelAt Z c q (op ⊤) := {
    toEquiv := e.toEquiv
    map_add' := e.map_add
    map_smul' := fun r w => by
      change e ((algebraMap ℂ (sectionRing Z (op ⊤)) r) • w) =
        (algebraMap ℂ (sectionRing Z (op ⊤)) r) • e w
      exact e.map_smul _ _ }
  exact (affineTopLogNumeratorEquiv A q t).symm.trans eℂ

/-- A native logarithmic numerator gives a section of the actual
logarithmic module sheaf on the affine chart. -/
def affineLogNumeratorSection (q : ℕ) (t : A) (ht : IsRegular t)
    (w : logNumeratorLattice (K := ℂ) q t) :
    (affineCartierLogModule A q t ht).val.obj (op ⊤) :=
  (affineCartierLogModuleIsoSheafifiedKernel A q t ht).inv.val.app (op ⊤)
    (((PresheafOfModules.sheafificationAdjunction
      (𝟙 (affineComplexScheme A).left.ringCatSheaf.obj)).unit.app
        (kernel (conormalWedgePresheaf (affineComplexScheme A) (affineDivisorSchemeInclusion A t) q))).app
      (op ⊤) (affineConormalKernelTopEquiv A q t ht w))

theorem affineLogNumeratorSection_inSheafification (q : ℕ) (t : A) (ht : IsRegular t)
    (w : logNumeratorLattice (K := ℂ) q t) :
    (affineCartierLogModuleIsoSheafifiedKernel A q t ht).hom.val.app (op ⊤)
        (affineLogNumeratorSection A q t ht w) =
      ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (affineComplexScheme A).left.ringCatSheaf.obj)).unit.app
          (kernel (conormalWedgePresheaf (affineComplexScheme A) (affineDivisorSchemeInclusion A t) q))).app
        (op ⊤) (affineConormalKernelTopEquiv A q t ht w) := by
  let e := affineCartierLogModuleIsoSheafifiedKernel A q t ht
  let K := kernel (conormalWedgePresheaf (affineComplexScheme A) (affineDivisorSchemeInclusion A t) q)
  let v := ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (affineComplexScheme A).left.ringCatSheaf.obj)).unit.app K).app
      (op ⊤) (affineConormalKernelTopEquiv A q t ht w)
  exact congrArg (fun k => k.val.app (op ⊤) v) e.inv_hom_id

#print axioms conormalKernelSectionEquiv
#print axioms conormalKernelSectionEquiv_inclusion
#print axioms affineConormalKernelTopEquiv
#print axioms affineLogNumeratorSection_inSheafification

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
