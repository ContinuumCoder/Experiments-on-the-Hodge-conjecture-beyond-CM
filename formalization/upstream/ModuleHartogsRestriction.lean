import MumfordUpstream.CubicWitnessExteriorHartogs
import OAI.AlgebraicGeometry.Comparison.Betti.Smooth.ExteriorFrames
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quasicoherent.Image

/-! Hartogs extension on an affine chart is an isomorphism of the
actual module sheaf with the pushforward from the punctured chart. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quasicoherent.Image
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- On an affine scheme, unique extension of all global sections of a
quasicoherent sheaf across a puncture detects its Hartogs isomorphism. -/
theorem moduleRestrictionUnit_isIso_of_affine_hartogs {X : Scheme.{0}} [IsAffine X]
    [IsLocallyNoetherian X] (U : X.Opens) (M : X.Modules)
    [M.IsQuasicoherent] [(M.restrict U.ι).IsQuasicoherent]
    (h : ∀ x : Γ(M,U), ∃! y : Γ(M,⊤), M.val.map (homOfLE (le_top : U ≤ ⊤)).op y = x) :
    IsIso ((Scheme.Modules.restrictAdjunction U.ι).unit.app M) := by
  let N := (Scheme.Modules.pushforward U.ι).obj (M.restrict U.ι)
  let η : M ⟶ N := (Scheme.Modules.restrictAdjunction U.ι).unit.app M
  let : N.IsQuasicoherent := quasiCompact_separated_directImage_affine U.ι _
  have hr : Function.Bijective (M.val.map (homOfLE (le_top : U ≤ ⊤)).op) := by
    constructor
    · intro a b he
      obtain ⟨x, hx, hu⟩ := h (M.val.map (homOfLE (le_top : U ≤ ⊤)).op b)
      exact (hu _ he).trans (hu _ rfl).symm
    · intro x
      exact (h x).exists
  have hu : U.ι ''ᵁ (U.ι ⁻¹ᵁ (⊤ : X.Opens)) = U := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_top_eq]
  let e := M.presheaf.mapIso (eqToIso hu.symm).op
  have he : η.app ⊤ ≫ e.hom = M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op := by
    change ((Scheme.Modules.restrictAdjunction U.ι).unit.app M).app ⊤ ≫ e.hom = _
    rw [Scheme.Modules.restrictAdjunction_unit_app_app]
    change M.presheaf.map (homOfLE (U.ι.image_preimage_le ⊤)).op ≫
      M.presheaf.map (eqToHom hu.symm).op = _
    rw [← Functor.map_comp]
    congr 1
  have hb : Function.Bijective (η.app ⊤ ≫ e.hom) := by
    rw [he]
    exact hr
  let : IsIso (η.app ⊤ ≫ e.hom) := (ConcreteCategory.isIso_iff_bijective _).mpr hb
  have : IsIso (η.app ⊤) := IsIso.of_isIso_comp_right (η.app ⊤) e.hom
  exact Quasicoherent.Scheme.Modules.isIso_of_isQuasicoherent_of_isIso_app_top η
    ((ConcreteCategory.isIso_iff_bijective _).mpr (ConcreteCategory.bijective_of_isIso (η.app ⊤)))

end
end MumfordUpstream

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section

private abbrev S := Spec (CommRingCat.of NewtonAmbientRing)
private abbrev U := witnessFiniteAffineEmbedding ⁻¹ᵁ witnessModelOutside
private abbrev Z := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ NewtonAmbientRing)))
private abbrev F (q : ℕ) := Exterior.ModuleSheaf.exteriorFormsModuleSheaf Z q

/-- The actual affine witness exterior sheaf is the pushforward of
its restriction to the complement of the two centers. -/
theorem witnessFiniteAffine_exterior_restrictUnit_isIso (q : ℕ) :
    IsIso ((Scheme.Modules.restrictAdjunction U.ι).unit.app (F q)) := by
  let : Smooth Z.hom := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)
  let : (F q).IsQuasicoherent := Smooth.ExteriorFrames.smooth_exteriorFormsModuleSheaf_quasicoherent Z q
  let : ((F q).restrict U.ι).IsQuasicoherent :=
    inferInstanceAs (((Scheme.Modules.restrictFunctor U.ι).obj (F q)).IsQuasicoherent)
  exact moduleRestrictionUnit_isIso_of_affine_hartogs U (F q) (witnessFiniteAffine_exterior_hartogs q)

#print axioms MumfordUpstream.moduleRestrictionUnit_isIso_of_affine_hartogs
#print axioms witnessFiniteAffine_exterior_restrictUnit_isIso

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
