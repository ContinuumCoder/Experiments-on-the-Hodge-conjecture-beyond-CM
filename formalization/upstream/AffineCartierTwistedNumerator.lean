import MumfordUpstream.CartierLogAffineRestriction
import MumfordUpstream.LocalTensorSectionBraiding

/-! The intrinsic global Cartier section and the affine numerator
section have the same normalization. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open Mumford.Cubic
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open MumfordUpstream.LocalTensorSectionBraiding

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

local instance monoidalModule (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X
local instance monoidalSheaf (X : Scheme.{0}) : MonoidalCategory (SheafOfModules X.ringCatSheaf) :=
  Monoidal.Scheme.Modules.monoidalCategory X

variable (A : Type) [CommRing A] [Algebra ℂ A]

private abbrev Z := affineComplexScheme A
private abbrev C (g : A) := affineDivisorSchemeInclusion A g

theorem affineLogNumeratorSection_eq_affineSection (q : ℕ) (g : A) (hg : IsRegular g)
    (w : logNumeratorLattice (K := ℂ) q g) :
    let U : (Z A).left.affineOpens := ⟨⊤,isAffineOpen_top (Spec (.of A))⟩
    let t := affineTopEquation A g
    let ht : IsRegular t := OAI.AlgebraicGeometry.Divisors.LineBundles.RegularRingEquiv.BundleCycles.regular_ringEquiv
      (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm g hg
    affineLogNumeratorSection A q g hg w =
      cartierLogAffineSectionFromNumerator (Z A) (C A g) q U t (affineTopConormalIdeal_principal A g)
        ht (affineDivisorSchemeInclusion_invertible A g hg) ((affineTopLogNumeratorEquiv A q g).symm w) := by
  intro U t ht
  let X := (Z A).left
  let c := C A g
  let I := affineDivisorSchemeInclusion_invertible A g hg
  let p : Γ(poleLine (Z A) c,⊤) := affineCartierNormalizedDual c U t (affineTopConormalIdeal_principal A g) ht
  let e := affinePoleLineIsoUnit A g hg
  let e₂ := (e ⊗ᵢ e) ≪≫ (ρ_ (𝟙_ X.Modules))
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let K := kernel (conormalWedgePresheaf (Z A) c q)
  let M : X.Modules := (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj K
  let W := poleLine (Z A) c
  let v := (adj.unit.app K).app (op ⊤) (affineConormalKernelTopEquiv A q g hg w)
  let u := PowerCancellationPairing.localMonoidalUnitSection X (⊤ : X.Opens)
  let E := affineCartierLogModuleIsoSheafifiedKernel A q g hg
  let F := cartierLogModuleIsoTwistedSheafifiedKernel (Z A) c q I
  let P := (Iso.refl M ⊗ᵢ e₂) ≪≫ (ρ_ M)
  have hp : e.hom.val.app (op ⊤) p = u := by
    have h := affinePoleLineIsoUnit_hom_normalized A g hg p
    dsimp only at h
    refine h.trans ?_
    exact congrArg ((TensorSections.monoidalUnitObjIso X).inv.val.app (op ⊤))
      (affineCartierNormalizedDual_evaluation c U t (affineTopConormalIdeal_principal A g) ht)
  have hp₂ : e₂.hom.val.app (op ⊤) (TensorSections.tensorSection W W ⊤ p p) = u := by
    change (ρ_ (𝟙_ X.Modules)).hom.val.app (op ⊤)
      ((e.hom ⊗ₘ e.hom).val.app (op ⊤) (TensorSections.tensorSection W W ⊤ p p)) = u
    rw [TensorFrameSections.tensorSection_map,hp,rightUnitor_tensorSection]
  let y := TensorSections.tensorSection M (W ⊗ W) ⊤ v (TensorSections.tensorSection W W ⊤ p p)
  have hy : P.hom.val.app (op ⊤) y = v := by
    change (ρ_ M).hom.val.app (op ⊤) ((𝟙 M ⊗ₘ e₂.hom).val.app (op ⊤) y) = v
    dsimp only [y]
    rw [TensorFrameSections.tensorSection_map,hp₂]
    exact rightUnitor_tensorSection M ⊤ v
  have hc : F.hom ≫ P.hom = E.hom := cartierLogModuleIsoTwisted_cancel (Z A) c q I e
  have hc' : E.inv ≫ F.hom = P.inv := by
    apply (cancel_mono P.hom).mp
    rw [Category.assoc,hc,E.inv_hom_id,P.inv_hom_id]
  let eval := SheafOfModules.evaluation.{0} X.ringCatSheaf (op ⊤)
  apply (eval.mapIso F).toLinearEquiv.injective
  change F.hom.val.app (op ⊤) (E.inv.val.app (op ⊤) v) =
    F.hom.val.app (op ⊤) (F.inv.val.app (op ⊤) y)
  exact (congrArg (fun f => f.val.app (op ⊤) v) hc').trans
    (((congrArg (P.inv.val.app (op ⊤)) hy).symm.trans
      (SectionIdentities.Scheme.Modules.iso_inv_hom_app_applyT P.symm (op ⊤) y)).trans
      (SectionIdentities.Scheme.Modules.iso_inv_hom_app_applyT F (op ⊤) y).symm)

#print axioms affineLogNumeratorSection_eq_affineSection

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
