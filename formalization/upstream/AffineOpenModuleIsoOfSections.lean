import MumfordUpstream.AffineModuleIsoFromSections
import MumfordUpstream.OpenModuleMapTopSections

/-! Linear equivalences of sections on an affine open give
isomorphisms of the actual restrictions of quasi-coherent modules. -/

namespace MumfordUpstream.AffineModuleIsoFromSections

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open Affine.SectionAdjunction.AffineSectionAdjunction
open Open.RestrictedSectionBases

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {X : Scheme.{0}} {M N : X.Modules} (U : X.Opens)

section Affine

variable [IsAffine U.toScheme] [(M.restrict U.ι).IsQuasicoherent] [(N.restrict U.ι).IsQuasicoherent]

/-- The affine section equivalence recovers an isomorphism of the
actual restricted modules with its specified top component. -/
def ofAffineOpenSections (e : Γ(M,U) ≃ₗ[Γ(X,U)] Γ(N,U)) : M.restrict U.ι ≅ N.restrict U.ι :=
  ofSections (X := U.toScheme) (M := M.restrict U.ι) (N := N.restrict U.ι)
    (restrictTopSectionEquiv U e).toModuleIso

theorem exists_affineOpenIsoWithTopSections (e : Γ(M,U) ≃ₗ[Γ(X,U)] Γ(N,U)) :
    ∃ a : M.restrict U.ι ≅ N.restrict U.ι, ∀ x : Γ(M.restrict U.ι,⊤),
      a.hom.app ⊤ x = restrictTopSectionEquiv U e x := by
  let E : Γ(M.restrict U.ι,⊤) ≃ₗ[Γ(U.toScheme,⊤)] Γ(N.restrict U.ι,⊤) := restrictTopSectionEquiv U e
  refine ⟨ofAffineOpenSections U e,?_⟩
  intro x
  have h := ofSections_global (X := U.toScheme) (M := M.restrict U.ι) (N := N.restrict U.ι) E.toModuleIso
  exact ConcreteCategory.congr_hom h x

end Affine

theorem openModuleMapValue_of_topSections (e : Γ(M,U) ≃ₗ[Γ(X,U)] Γ(N,U))
    (a : M.restrict U.ι ⟶ N.restrict U.ι)
    (htop : ∀ z : Γ(M.restrict U.ι,⊤), a.app ⊤ z = restrictTopSectionEquiv U e z)
    (x : Γ(M,U)) :
    OpenModule.MapValues.openModuleMapValue U.ι a U U.opensRange_ι.ge x = e x := by
  let c := moduleRestrictTopIso M U
  let d := moduleRestrictTopIso N U
  let s : Γ(M.restrict U.ι, ⊤) := c.inv x
  refine (openModuleMapValue_top U a x).trans ((congrArg d.hom (htop s)).trans ?_)
  change d.hom (d.inv (e (c.hom s))) = e x
  have hc : c.hom (c.inv x) = x := ConcreteCategory.congr_hom c.inv_hom_id x
  exact (ConcreteCategory.congr_hom d.inv_hom_id _).trans (congrArg e hc)

#print axioms exists_affineOpenIsoWithTopSections
#print axioms openModuleMapValue_of_topSections

end
end MumfordUpstream.AffineModuleIsoFromSections
