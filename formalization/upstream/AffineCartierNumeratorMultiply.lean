import MumfordUpstream.AffineCartierNumeratorEmbedding
import MumfordUpstream.AffineCartierTwistedNumerator
import MumfordUpstream.AlgebraicAffineLogNumeratorLinearity
import MumfordUpstream.AffineQuasiCoherentSectionMaps
import OAI.AlgebraicGeometry.SheafCohomology.AffineH

/-! Multiplication by the local Cartier equation on the actual log module
is the ordinary numerator map followed by the regular inclusion. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite KaehlerDifferential
open Mumford.Cubic MumfordUpstream.AffineQuasiCoherentSectionMaps
open OAI.AlgebraicGeometry.SheafCohomology.AffineH.Projective
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option maxRecDepth 13000

variable (A : Type) [CommRing A] [Algebra ℂ A] [Module.Free A Ω[A⁄ℂ]]

/-- On the affine chart, multiplying a logarithmic form by its defining
equation produces the ordinary numerator followed by the log inclusion. -/
theorem affineCartierLogNumeratorEmbedding_comp_regular (q : ℕ) (g : A) (hg : IsRegular g) :
    affineCartierLogNumeratorEmbedding A q g hg ≫
      regularToCartierLogModule (affineComplexScheme A) (affineDivisorSchemeInclusion A g) q
        (affineDivisorSchemeInclusion_invertible A g hg) =
      globalSmulHom (affineCartierLogModule A q g hg) (affineTopEquation A g) := by
  let Z := affineComplexScheme A
  let D := affineDivisorSchemeInclusion A g
  let : IsClosedImmersion D := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let hD := affineDivisorSchemeInclusion_invertible A g hg
  let U : Z.left.affineOpens := ⟨⊤,isAffineOpen_top (Spec (CommRingCat.of A))⟩
  let t := affineTopEquation A g
  let E := affineTopLogNumeratorEquiv A q g
  let S := affineCartierLogModule A q g hg
  let I := regularToCartierLogModule Z D q hD
  let M := (exteriorModulePresheaf Z q)
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 Z.left.ringCatSheaf.obj)).unit.app M
  let hT := affineTopConormalIdeal_principal A g
  let ht : IsRegular t :=
    OAI.AlgebraicGeometry.Divisors.LineBundles.RegularRingEquiv.BundleCycles.regular_ringEquiv
      (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm g hg
  apply hom_ext_of_sections (affineCartierLogModule_fromTilde_isIso A q g hg)
  apply ConcreteCategory.hom_ext
  intro w
  obtain ⟨v,rfl⟩ := (affineLogNumeratorSection_bijective A q g hg).surjective w
  let s := affineLogNumeratorSection A q g hg v
  let u := E.symm v
  have hI := regularToCartierLogModule_affineNumerator Z D q U t hT ht hD u.val
  have hw : regularLogNumerator q t u.val = t • u := rfl
  have hu : E (t • u) = g • v := by
    rw [affineTopLogNumeratorEquiv_smul]
    have ht' : (affineTopSectionAlgEquiv A) t = g := (affineTopSectionAlgEquiv A).apply_symm_apply g
    rw [ht', E.apply_symm_apply]
  have hV := affineLogNumeratorSection_eq_affineSection A q g hg (g • v)
  change affineLogNumeratorSection A q g hg (g • v) =
    cartierLogAffineSectionFromNumerator Z D q U t hT ht hD (E.symm (g • v)) at hV
  have hInv : E.symm (g • v) = t • u := by rw [← hu,LinearEquiv.symm_apply_apply]
  rw [hInv] at hV
  have hReg : I.val.app (op ⊤) (η.app (op ⊤) u.val) =
      cartierLogAffineSectionFromNumerator Z D q U t hT ht hD (t • u) := by
    exact hI.trans (congrArg (cartierLogAffineSectionFromNumerator Z D q U t hT ht hD) hw)
  have hSmul : affineLogNumeratorSection A q g hg (g • v) = t • s :=
    (affineLogNumeratorModuleEquiv A q g hg).map_smul g v
  change I.val.app (op ⊤) ((affineCartierLogNumeratorEmbedding A q g hg).val.app (op ⊤) s) =
    (globalSmulHom S t).val.app (op ⊤) s
  have hMul : (globalSmulHom S t).val.app (op ⊤) s = t • s := by
    let j := (homOfLE (show (⊤ : Z.left.Opens) ≤ ⊤ from le_top)).op
    have hj : j = 𝟙 (op ⊤) := Subsingleton.elim _ _
    have he := (Z.left.presheaf.congr_map hj).trans (Z.left.presheaf.map_id (op ⊤))
    change (Z.left.presheaf.map j t) • s = _
    exact congrArg (fun a => a • s) (ConcreteCategory.congr_hom he t)
  have hn : (affineCartierLogNumeratorEmbedding A q g hg).val.app (op ⊤) s = (η.app (op ⊤)) u.val :=
    affineCartierLogNumeratorEmbedding_apply A q g hg v
  exact (congrArg (I.val.app (op ⊤)) hn).trans (hReg.trans (hV.symm.trans (hSmul.trans hMul.symm)))

#print axioms affineCartierLogNumeratorEmbedding_comp_regular

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
