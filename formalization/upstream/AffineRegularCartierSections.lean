import MumfordUpstream.AffineCartierTwistedNumerator
import MumfordUpstream.AlgebraicAffineLogNumeratorLinearity
import MumfordUpstream.AffineOrdinaryExteriorSections
import MumfordUpstream.AlgebraicCartierRegularLogInclusion

/-! On a principal affine chart the ordinary form entering the actual
Cartier module has its numerator multiplied by the chosen equation. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite KaehlerDifferential
open Mumford.Cubic MumfordUpstream.CubicProjectiveExteriorSections
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option maxRecDepth 15000

attribute [local instance] sectionAlgebra

variable (A : Type) [CommRing A] [Algebra ℂ A] [Module.Free A Ω[A⁄ℂ]]

theorem affineRegularInclusion_section (q : ℕ) (g : A) (hg : IsRegular g)
    (w : ⋀[A]^q Ω[A⁄ℂ]) :
    let Z := affineComplexScheme A
    let D := affineDivisorSchemeInclusion A g
    (regularToCartierLogModule Z D q (affineDivisorSchemeInclusion_invertible A g hg)).val.app (op ⊤)
      (affineOrdinaryExteriorSection A q w) = affineLogNumeratorSection A q g hg (regularLogNumerator q g w) := by
  intro Z D
  let : IsClosedImmersion D := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let U : Z.left.affineOpens := ⟨⊤,isAffineOpen_top (Spec (CommRingCat.of A))⟩
  let t := affineTopEquation A g
  let E := affineTopLogNumeratorEquiv A q g
  let e := affineTopSectionAlgEquiv A
  let v := formsMap (CommAlgCat.ofHom e.symm.toAlgHom) q w
  let hT := affineTopConormalIdeal_principal A g
  let ht : IsRegular t :=
    OAI.AlgebraicGeometry.Divisors.LineBundles.RegularRingEquiv.BundleCycles.regular_ringEquiv
      (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm g hg
  let hD := affineDivisorSchemeInclusion_invertible A g hg
  have hReg := regularToCartierLogModule_affineNumerator Z D q U t hT ht hD v
  have hV := affineLogNumeratorSection_eq_affineSection A q g hg (regularLogNumerator q g w)
  have hE : E (regularLogNumerator q t v) = regularLogNumerator q g w := by
    apply Subtype.ext
    change formsMap (CommAlgCat.ofHom e.toAlgHom) q (t • v) = g • w
    rw [formsMap_smul]
    change e (e.symm g) • formsMap (CommAlgCat.ofHom e.toAlgHom) q
      (formsMap (CommAlgCat.ofHom e.symm.toAlgHom) q w) = g • w
    rw [e.apply_symm_apply,← formsMap_comp]
    have hid : CommAlgCat.ofHom e.symm.toAlgHom ≫ CommAlgCat.ofHom e.toAlgHom = 𝟙 _ := by
      apply CommAlgCat.hom_ext
      exact AlgHom.ext e.apply_symm_apply
    rw [hid]
    let B := CommAlgCat.of ℂ A
    let H := formsFunctor (R := ℂ) q
    have he' : formsMap (𝟙 B) q w = w := by
      change H.map (𝟙 B) w = w
      rw [H.map_id]
      rfl
    exact congrArg (g • ·) he'
  change _ = cartierLogAffineSectionFromNumerator Z D q U t hT ht hD
    (E.symm (regularLogNumerator q g w)) at hV
  rw [← hE,LinearEquiv.symm_apply_apply] at hV
  exact hReg.trans (hV.symm.trans (congrArg (affineLogNumeratorSection A q g hg) hE))

#print axioms affineRegularInclusion_section

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
