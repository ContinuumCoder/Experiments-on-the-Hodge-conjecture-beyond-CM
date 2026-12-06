import MumfordUpstream.AlgebraicAffineCartierSections
import MumfordUpstream.AlgebraicCartierRegularLogInclusion
import OAI.AlgebraicGeometry.Comparison.Betti.Analytification.ModuleExact
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-! Multiplication by the principal equation views the actual
affine logarithmic module as a submodule of ordinary numerators. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open Mumford.Cubic
open MumfordUpstream.LocalTensorSectionBraiding
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Analytification.ModuleExact
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Divisors.LineBundles.Affine.OpenPrincipalIdealModule.BundleCycles
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 17000

local instance chartMonoidalModule (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X
local instance chartMonoidalSheaf (X : Scheme.{0}) : MonoidalCategory (SheafOfModules X.ringCatSheaf) :=
  Monoidal.Scheme.Modules.monoidalCategory X
local instance chartSheafificationLocalization (X : Scheme.{0}) :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).IsLocalization
      (OfModulesMonoidal.PresheafOfModules.sheafificationW (𝟙 X.ringCatSheaf.obj)) := by
  change (PresheafOfModules.sheafification
    (𝟙 (⟨X.sheaf.obj ⋙ forget₂ CommRingCat RingCat,
      X.ringCatSheaf.property⟩ : TopCat.Sheaf RingCat X).obj)).IsLocalization
    (OfModulesMonoidal.PresheafOfModules.sheafificationW
      (𝟙 (⟨X.sheaf.obj ⋙ forget₂ CommRingCat RingCat,
        X.ringCatSheaf.property⟩ : TopCat.Sheaf RingCat X).obj))
  infer_instance
local instance chartSheafificationMonoidal (X : Scheme.{0}) :
    (OfModulesMonoidal.PresheafOfModules.sheafificationW (𝟙 X.ringCatSheaf.obj)).IsMonoidal := by
  change (OfModulesMonoidal.PresheafOfModules.sheafificationW
    (𝟙 (⟨X.sheaf.obj ⋙ forget₂ CommRingCat RingCat,
      X.ringCatSheaf.property⟩ : TopCat.Sheaf RingCat X).obj)).IsMonoidal
  infer_instance

variable (A : Type) [CommRing A] [Algebra ℂ A]

private abbrev Z := affineComplexScheme A
private abbrev c (t : A) := affineDivisorSchemeInclusion A t
private abbrev F := PresheafOfModules.sheafification (𝟙 (Z A).left.ringCatSheaf.obj)

private def untwistOrdinaryTensor (q : ℕ) (t : A) (ht : IsRegular t) :
    (F A).obj (conormalIdealPresheaf (Z A) (c A t) ⊗ exteriorModulePresheaf (Z A) q) ≅
      exteriorModuleSheaf (Z A) q :=
  (conormalTensorSheafIso (Z A) (c A t) q).symm ≪≫
    (affineIdealModuleIsoUnit A t ht ⊗ᵢ Iso.refl (exteriorModuleSheaf (Z A) q)) ≪≫
    (λ_ (exteriorModuleSheaf (Z A) q))

/-- The actual Cartier module maps to its ordinary numerator using the
chosen global principal equation. -/
def affineCartierLogNumeratorEmbedding (q : ℕ) (t : A) (ht : IsRegular t) :
    affineCartierLogModule A q t ht ⟶ exteriorModuleSheaf (Z A) q :=
  (affineCartierLogModuleIsoSheafifiedKernel A q t ht).hom ≫
    (F A).map (kernel.ι (conormalWedgePresheaf (Z A) (c A t) q)) ≫ (untwistOrdinaryTensor A q t ht).hom

instance affineCartierLogNumeratorEmbedding_mono (q : ℕ) (t : A) (ht : IsRegular t) :
    Mono (affineCartierLogNumeratorEmbedding A q t ht) := by
  let w := conormalWedgePresheaf (Z A) (c A t) q
  have h : (PreservesKernel.iso (F A) w).hom ≫ kernel.ι ((F A).map w) = (F A).map (kernel.ι w) := by
    rw [PreservesKernel.iso_hom]
    exact kernelComparison_comp_ι _ _
  have : Mono ((F A).map (kernel.ι w)) := h ▸ mono_comp (PreservesKernel.iso (F A) w).hom (kernel.ι ((F A).map w))
  exact mono_comp (affineCartierLogModuleIsoSheafifiedKernel A q t ht).hom
    ((F A).map (kernel.ι w) ≫ (untwistOrdinaryTensor A q t ht).hom)

/-- The algebraic numerator embedding sends the actual logarithmic
section to the literal ordinary numerator under the affine frame. -/
theorem affineCartierLogNumeratorEmbedding_apply (q : ℕ) (t : A) (ht : IsRegular t)
    (w : logNumeratorLattice (K := ℂ) q t) :
    let v := (affineTopLogNumeratorEquiv A q t).symm w
    (affineCartierLogNumeratorEmbedding A q t ht).val.app (op ⊤) (affineLogNumeratorSection A q t ht w) =
      ((PresheafOfModules.sheafificationAdjunction (𝟙 (Z A).left.ringCatSheaf.obj)).unit.app
        (exteriorModulePresheaf (Z A) q)).app (op ⊤) v.val := by
  intro v
  let z := Z A
  let X := z.left
  let d := c A t
  let U : X.affineOpens := ⟨⊤,isAffineOpen_top (Spec (.of A))⟩
  let J := conormalIdealPresheaf z d
  let O := exteriorModulePresheaf z q
  let K := kernel (conormalWedgePresheaf z d q)
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let a := affineOpenPrincipalIdealSection d U (affineTopEquation A t) (affineTopConormalIdeal_principal A t)
  let r := chosenPrincipalGenerator (conormalIdeal z d (op ⊤)) (affineTopEquation A t) (affineTopConormalIdeal_principal A t)
  let R := sectionRing z (op ⊤)
  let S := conormalTensorSheafIso z d q
  let E := affineIdealModuleIsoUnit A t ht
  let s := affineConormalKernelTopEquiv A q t ht w
  let u := PowerCancellationPairing.localMonoidalUnitSection X ⊤
  let M := exteriorModuleSheaf z q
  let I := SchemeIdealModule.BundleCycles.schemeIdealModule d
  let vS : Γ(M,⊤) := (adj.unit.app O).app (op ⊤) v.val
  have h₁ := affineLogNumeratorSection_inSheafification A q t ht w
  have h₂ : ((F A).map (kernel.ι (conormalWedgePresheaf z d q))).val.app (op ⊤)
      ((adj.unit.app K).app (op ⊤) s) = (adj.unit.app (J ⊗ O)).app (op ⊤) (r ⊗ₜ[R] v.val) := by
    have hn := congrArg (fun f => f.app (op ⊤) s) (adj.unit.naturality (kernel.ι (conormalWedgePresheaf z d q)))
    have ht' := affineTopConormalIdeal_principal A t
    have hr : IsRegular (affineTopEquation A t) :=
      OAI.AlgebraicGeometry.Divisors.LineBundles.RegularRingEquiv.BundleCycles.regular_ringEquiv
        (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm t ht
    have hk : (kernel.ι (conormalWedgePresheaf z d q)).app (op ⊤) s = r ⊗ₜ[R] v.val := by
      exact (conormalKernelSectionEquiv_inclusion z d q (op ⊤) (affineTopEquation A t) ht' hr v).trans
        (principalConormalTensorFrame_apply _ q _ ht' hr v.val)
    exact hn.symm.trans (congrArg ((adj.unit.app (J ⊗ O)).app (op ⊤)) hk)
  have ha := conormalIdealSheafIso_affineOpenGenerator z d U (affineTopEquation A t) (affineTopConormalIdeal_principal A t)
  have h₃ : S.hom.val.app (op ⊤) (TensorSections.tensorSection I M ⊤ a vS) =
      (adj.unit.app (J ⊗ O)).app (op ⊤) (r ⊗ₜ[R] v.val) := by
    let L := F A
    let m := Localization.Monoidal.μ L
      (OfModulesMonoidal.PresheafOfModules.sheafificationW (𝟙 X.ringCatSheaf.obj)) (Iso.refl _) J O
    change m.hom.val.app (op ⊤)
      (((conormalIdealSheafIso z d).hom ⊗ₘ (𝟙 M)).val.app (op ⊤) (TensorSections.tensorSection I M ⊤ a vS)) = _
    rw [TensorFrameSections.tensorSection_map]
    exact (congrArg (fun x => m.hom.val.app (op ⊤) (TensorSections.tensorSection (L.obj J) M ⊤ x vS)) ha).trans
      (sheafification_tensorUnitSections z J O ⊤ r v.val)
  have h₃i : S.inv.val.app (op ⊤) ((adj.unit.app (J ⊗ O)).app (op ⊤) (r ⊗ₜ[R] v.val)) =
      TensorSections.tensorSection I M ⊤ a vS :=
    (congrArg (S.inv.val.app (op ⊤)) h₃).symm.trans
      (SectionIdentities.Scheme.Modules.iso_inv_hom_app_applyT S.symm (op ⊤) _)
  have h₄ : E.hom.val.app (op ⊤) a = u := by
    have ha' : E.inv.val.app (op ⊤) u = a := affineIdealModuleIsoUnit_inv_normalized A t ht
    exact (congrArg (E.hom.val.app (op ⊤)) ha').symm.trans
      (SectionIdentities.Scheme.Modules.iso_inv_hom_app_applyT E (op ⊤) u)
  have h₅ : (λ_ M).hom.val.app (op ⊤)
      ((E.hom ⊗ₘ (𝟙 M)).val.app (op ⊤) (TensorSections.tensorSection I M ⊤ a vS)) = vS := by
    rw [TensorFrameSections.tensorSection_map]
    exact (congrArg (fun x => (λ_ M).hom.val.app (op ⊤)
      (TensorSections.tensorSection (𝟙_ X.Modules) M ⊤ x vS)) h₄).trans (leftUnitor_tensorSection M ⊤ vS)
  change (λ_ M).hom.val.app (op ⊤) ((E.hom ⊗ₘ (𝟙 M)).val.app (op ⊤)
    (S.inv.val.app (op ⊤) (((F A).map (kernel.ι (conormalWedgePresheaf z d q))).val.app (op ⊤)
      ((affineCartierLogModuleIsoSheafifiedKernel A q t ht).hom.val.app (op ⊤)
        (affineLogNumeratorSection A q t ht w))))) = vS
  have h := (congrArg (S.inv.val.app (op ⊤))
    ((congrArg (((F A).map (kernel.ι (conormalWedgePresheaf z d q))).val.app (op ⊤)) h₁).trans h₂)).trans h₃i
  exact (congrArg (fun x => (λ_ M).hom.val.app (op ⊤) ((E.hom ⊗ₘ (𝟙 M)).val.app (op ⊤) x)) h).trans h₅

#print axioms affineCartierLogNumeratorEmbedding_apply

variable [IsIntegral (Z A).left] [Smooth (Z A).hom]

instance analytifiedCartierLogNumeratorEmbedding_mono (q : ℕ) (t : A) (ht : IsRegular t) :
    Mono ((Holomorphic.StructureMorphism.algebraicModuleHolomorphicAnalytification (Z A)).map
      (affineCartierLogNumeratorEmbedding A q t ht)) := by
  let L := Holomorphic.StructureMorphism.algebraicModuleHolomorphicAnalytification (Z A)
  let : PreservesFiniteLimits L := holomorphicModuleAnalytification_preservesFiniteLimits (Z A)
  let f := affineCartierLogNumeratorEmbedding A q t ht
  let : Mono f := affineCartierLogNumeratorEmbedding_mono A q t ht
  have : PreservesLimit (cospan f f) L := inferInstance
  exact preserves_mono_of_preservesLimit L f

#print axioms affineCartierLogNumeratorEmbedding_mono
#print axioms analytifiedCartierLogNumeratorEmbedding_mono

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
