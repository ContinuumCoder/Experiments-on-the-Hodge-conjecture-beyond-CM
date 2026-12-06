import MumfordUpstream.ModuleHartogsRestriction
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.ModuleIsomorphisms

/-! Detect an isomorphism of actual quasicoherent sheaves on an open
from its evaluation on affine neighborhoods in the ambient scheme. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

theorem moduleMap_restrict_isIso_of_affine_neighborhoods {X : Scheme.{0}} {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N) (D : X.Opens)
    (h : ∀ x : D, ∃ U : X.Opens, U ≤ D ∧ (x : X) ∈ U ∧ IsAffineOpen U ∧
      Function.Bijective (φ.val.app (op U))) :
    IsIso ((Scheme.Modules.restrictFunctor D.ι).map φ) := by
  let R := Scheme.Modules.restrictFunctor D.ι
  apply Local.ModuleIsomorphisms.moduleMap_isIso_of_locally (R.map φ)
  intro x
  obtain ⟨U, hUD, hx, hA, hb⟩ := h x
  let V := D.ι ⁻¹ᵁ U
  have he : D.ι ''ᵁ V = U := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr hUD]
  let e : V.toScheme ≅ U.toScheme := D.ι.isoImage V ≪≫ X.isoOfEq he
  let : IsAffine U.toScheme := hA
  let : IsAffine V.toScheme := IsAffine.of_isIso e.hom
  let S := Scheme.Modules.restrictFunctor V.ι
  have hv : D.ι ''ᵁ (V.ι ''ᵁ (⊤ : V.toScheme.Opens)) = U :=
    (congrArg (D.ι ''ᵁ ·) V.ι_image_top).trans he
  have fTop : IsIso ((S.map (R.map φ)).val.app (op ⊤)) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    change Function.Bijective (φ.val.app (op (D.ι ''ᵁ (V.ι ''ᵁ (⊤ : V.toScheme.Opens)))))
    rw [hv]
    exact hb
  have hS : IsIso (S.map (R.map φ)) :=
    Quasicoherent.Scheme.Modules.isIso_of_isQuasicoherent_of_isIso_app_top _ fTop
  exact ⟨V, hx, (Power.Nonvanishing.isIso_restrict_map_iff V.ι (R.map φ)).mp hS⟩

#print axioms moduleMap_restrict_isIso_of_affine_neighborhoods

end
end MumfordUpstream
