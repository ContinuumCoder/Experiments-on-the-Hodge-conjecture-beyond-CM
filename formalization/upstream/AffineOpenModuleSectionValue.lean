import MumfordUpstream.AffineOverlapModuleGluing
import Mathlib.LinearAlgebra.Span.Basic

/-! Affine module isomorphisms specified by their sections can be
tested on the generators restricted from the larger affine open. -/

namespace MumfordUpstream.AffineModuleIsoFromSections

open AlgebraicGeometry CategoryTheory Opposite Set
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open Affine.SectionAdjunction.AffineSectionAdjunction
open Open.RestrictedSectionBases Module.OpenMapGluing

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {X : Scheme.{0}} {M N : X.Modules} (U : X.Opens) [IsAffine U.toScheme]
  [(M.restrict U.ι).IsQuasicoherent] [(N.restrict U.ι).IsQuasicoherent]

def isoOnOpenOfSections (e : Γ(M,U) ≃ₗ[Γ(X,U)] Γ(N,U)) : M.restrict U.ι ≅ N.restrict U.ι :=
  ofSections (restrictTopSectionEquiv U e).toModuleIso

theorem isoOnOpenOfSections_top (e : Γ(M,U) ≃ₗ[Γ(X,U)] Γ(N,U)) (x : Γ(M,U)) :
    moduleMapOnOpen U (isoOnOpenOfSections U e).hom U le_rfl x = e x := by
  let c := moduleRestrictTopIso M U
  let d := moduleRestrictTopIso N U
  let φ := (isoOnOpenOfSections U e).hom
  change OpenModule.MapValues.openModuleMapValue U.ι φ U U.opensRange_ι.ge x = e x
  rw [openModuleMapValue_top]
  let e' : (sections U.toScheme).obj (M.restrict U.ι) ≅ (sections U.toScheme).obj (N.restrict U.ι) :=
    (restrictTopSectionEquiv U e).toModuleIso
  have he := ofSections_global (X := U.toScheme) (M := M.restrict U.ι) (N := N.restrict U.ι) e'
  have h := ConcreteCategory.congr_hom he (c.inv x)
  change φ.app ⊤ (c.inv x) = d.inv (e (c.hom (c.inv x))) at h
  rw [h]
  have hx : c.hom (c.inv x) = x := ConcreteCategory.congr_hom c.inv_hom_id x
  rw [hx]
  exact ConcreteCategory.congr_hom d.inv_hom_id (e x)

/-- A linear map on a smaller open is identified by its values on
sections restricted from the original affine chart. -/
theorem isoOnOpenOfSections_restriction {V : X.Opens} (h : V ≤ U)
    (e : Γ(M,U) ≃ₗ[Γ(X,U)] Γ(N,U)) (f : Γ(M,V) →ₗ[Γ(X,V)] Γ(N,V))
    (hspan : Submodule.span Γ(X,V) (range (M.presheaf.map (homOfLE h).op)) = ⊤)
    (he : ∀ x : Γ(M,U), f (M.presheaf.map (homOfLE h).op x) = N.presheaf.map (homOfLE h).op (e x)) :
    moduleMapOnOpen U (isoOnOpenOfSections U e).hom V h = f := by
  apply LinearMap.ext_on_range hspan
  intro x
  let φ := (isoOnOpenOfSections U e).hom
  have hh := OpenModule.MapValues.openModuleMapValue_natural U.ι φ h U.opensRange_ι.ge
    (h.trans U.opensRange_ι.ge) x
  change moduleMapOnOpen U φ V h (M.presheaf.map (homOfLE h).op x) =
    N.presheaf.map (homOfLE h).op (moduleMapOnOpen U φ U le_rfl x) at hh
  exact hh.trans ((congrArg (N.presheaf.map (homOfLE h).op) (isoOnOpenOfSections_top U e x)).trans (he x).symm)

#print axioms isoOnOpenOfSections_restriction

end
end MumfordUpstream.AffineModuleIsoFromSections
