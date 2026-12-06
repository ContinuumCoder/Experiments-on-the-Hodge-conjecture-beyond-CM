import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenModule.MapImageValues
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Open.RestrictedSectionBases

/-! Values on the original open agree with the top component of the
restricted module map under the canonical section isomorphisms. -/

namespace MumfordUpstream.AffineModuleIsoFromSections

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open Open.RestrictedSectionBases

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {X : Scheme.{0}} {M N : X.Modules} (U : X.Opens)

theorem openModuleMapValue_top (φ : M.restrict U.ι ⟶ N.restrict U.ι) (x : Γ(M,U)) :
    OpenModule.MapValues.openModuleMapValue U.ι φ U U.opensRange_ι.ge x =
      (moduleRestrictTopIso N U).hom (φ.app ⊤ ((moduleRestrictTopIso M U).inv x)) := by
  let W : U.toScheme.Opens := ⊤
  let V := U.ι ''ᵁ W
  let h : U ≤ V := U.ι_image_top.ge
  let s : Γ(M,V) := (moduleRestrictTopIso M U).inv x
  have hmap (P : X.Modules) (t : Γ(P,V)) :
      P.presheaf.map (homOfLE h).op t = (moduleRestrictTopIso P U).hom t := by
    change P.presheaf.map (homOfLE h).op t =
      P.presheaf.map (eqToHom U.ι_image_top.symm).op t
    have he : (homOfLE h : U ⟶ V) = eqToHom U.ι_image_top.symm :=
      Subsingleton.elim _ _
    rw [he]
  have hx : M.presheaf.map (homOfLE h).op s = x :=
    (hmap M s).trans (ConcreteCategory.congr_hom (moduleRestrictTopIso M U).inv_hom_id x)
  have hn := OpenModule.MapValues.openModuleMapValue_natural U.ι φ h
    (U.ι.image_le_opensRange W) U.opensRange_ι.ge s
  rw [hx, OpenModule.MapImageValues.openModuleMapValue_image] at hn
  exact hn.trans (hmap N (φ.app W s))

#print axioms openModuleMapValue_top

end
end MumfordUpstream.AffineModuleIsoFromSections
