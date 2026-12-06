import MumfordUpstream.AffineFlatModuleCohomology
import MumfordUpstream.LocalHigherDirectImage
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

/-! Test a quasicoherent higher direct image on an affine basis using
faithfully flat affine refinements. -/

namespace MumfordUpstream.HigherDirectImageFaithfullyFlatLocal

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace Opposite
open MumfordUpstream.LocalHigherDirectImage MumfordUpstream.AffineFlatModuleCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {X S : Scheme.{0}} (π : X ⟶ S)

abbrev schemeHZero {Y : Scheme.{0}} (M : Y.Modules) (n : ℕ) : Prop :=
  IsZero ((Sheaf.functorH (Opens.grothendieckTopology Y) n).obj ((SheafOfModules.toSheaf Y.ringCatSheaf).obj M))

/-- A cover by opens produces an affine basis subordinate to the cover. -/
theorem affineBasis_subordinate {I : Type} (W : I → S.Opens) (hW : ∀ x : S, ∃ i, x ∈ W i) :
    Opens.IsBasis {U : S.Opens | IsAffineOpen U ∧ ∃ i, U ≤ W i} := by
  rw [Opens.isBasis_iff_nbhd]
  intro U x hx
  obtain ⟨i,hi⟩ := hW x
  obtain ⟨V,hV,hxV,hVU⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ U ⊓ W i from ⟨hx,hi⟩)
  exact ⟨V,⟨hV,⟨i,hVU.trans inf_le_right⟩⟩,hxV,hVU.trans inf_le_left⟩

/-- A sufficient condition for higher direct-image vanishing. Each
affine open of the chosen basis can use a different faithfully flat cover. -/
theorem higherDirectImage_isZero_of_affineRefinements [X.IsSeparated] [QuasiCompact π]
    (M : X.Modules) [M.IsQuasicoherent] (n : ℕ)
    (B : Set S.Opens) (hB : Opens.IsBasis B) (hAff : ∀ V ∈ B, IsAffineOpen V)
    (hVanishing : ∀ V ∈ B, ∃ (T Y : Scheme.{0}) (g : T ⟶ V.toScheme) (a : Y ⟶ (π ⁻¹ᵁ V).toScheme) (ρ : Y ⟶ T),
      IsAffine T ∧ Flat g ∧ Surjective g ∧ IsPullback a ρ (π ∣_ V) g ∧
        schemeHZero ((Scheme.Modules.pullback a).obj (M.restrict (π ⁻¹ᵁ V).ι)) (n+1)) :
    IsZero (((TopCat.Sheaf.pushforward AddCommGrpCat π.base).rightDerived (n+1)).obj
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj M)) := by
  apply higherDirectImage_isZero_of_basis _ _ hB n
  intro V hV
  let U : S.Opens := V
  obtain ⟨T,Y,g,a,ρ,hT,hFlat,hSurj,H,hz⟩ := hVanishing U hV
  let : IsAffine U.toScheme := hAff U hV
  let : IsAffine T := hT
  let : Flat g := hFlat
  let : Surjective g := hSurj
  let : CompactSpace (π ⁻¹ᵁ U).toScheme :=
    isCompact_iff_compactSpace.mp (QuasiCompact.isCompact_preimage (f := π) (U : Set S) U.isOpen (hAff U hV).isCompact)
  let : ((π ⁻¹ᵁ U).toScheme).IsSeparated := ⟨by rw [← terminal.comp_from (π ⁻¹ᵁ U).ι]; infer_instance⟩
  have vanishes := affineSchemeCohomology_isZero_of_flat_surjective H (M.restrict (π ⁻¹ᵁ U).ι) (n+1) hz
  exact AddCommGrpCat.isZero_iff_subsingleton.mp vanishes

#print axioms higherDirectImage_isZero_of_affineRefinements

end
end MumfordUpstream.HigherDirectImageFaithfullyFlatLocal
