import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quasicoherent.Coproducts
import Mathlib.Algebra.Category.ModuleCat.Products

/-! Sections of a finite product of module sheaves are the product of
the sections, with the literal restriction maps. -/

namespace MumfordUpstream.SchemeFiniteProductSections

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {X : Scheme.{0}} {I : Type} [Finite I] (F : I → X.Modules)

local instance : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts

theorem product_isQuasicoherent (h : ∀ i, (F i).IsQuasicoherent) : (∏ᶜ F).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso (biproductIso F).symm
    (Quasicoherent.Coproducts.module_quasicoherent_coproduct F h)

private abbrev eval (U : X.Opens) := SheafOfModules.evaluation X.ringCatSheaf (op U)

private abbrev projections (U : X.Opens) := fun i => (eval U).obj (F i)

/-- Evaluation on the literal product projections identifies sections
of the product with the product of the coordinate sections. -/
def sectionsEquiv (U : X.Opens) : Γ(∏ᶜ F,U) ≃ₗ[Γ(X,U)] (∀ i, Γ(F i,U)) :=
  ((PreservesProduct.iso (eval U) F) ≪≫ ModuleCat.piIsoPi (projections F U)).toLinearEquiv

theorem sectionsEquiv_apply (U : X.Opens) (s : Γ(∏ᶜ F,U)) (i : I) :
    sectionsEquiv F U s i = (Pi.π F i).val.app (op U) s := by
  let h := (ModuleCat.piIsoPi (projections F U)).hom
  let π := ModuleCat.ofHom (LinearMap.proj i : (∀ j, Γ(F j,U)) →ₗ[Γ(X,U)] Γ(F i,U))
  have hh : h ≫ π = Pi.π (projections F U) i := ModuleCat.piIsoPi_hom_ker_subtype _ i
  have he : (PreservesProduct.iso (eval U) F).hom ≫ h ≫ π = (eval U).map (Pi.π F i) := by
    rw [hh, PreservesProduct.iso_hom, piComparison_comp_π]
  exact ConcreteCategory.congr_hom he s

theorem sectionsEquiv_restrict {U V : X.Opens} (h : V ≤ U) (s : Γ(∏ᶜ F,U)) (i : I) :
    sectionsEquiv F V ((∏ᶜ F).presheaf.map (homOfLE h).op s) i =
      (F i).presheaf.map (homOfLE h).op (sectionsEquiv F U s i) := by
  rw [sectionsEquiv_apply F V, sectionsEquiv_apply F U]
  exact PresheafOfModules.naturality_apply (Pi.π F i).val (homOfLE h).op s

#print axioms sectionsEquiv_restrict

end
end MumfordUpstream.SchemeFiniteProductSections
