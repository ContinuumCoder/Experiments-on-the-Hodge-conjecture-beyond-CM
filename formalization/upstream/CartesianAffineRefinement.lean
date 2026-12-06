import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! Restriction of a Cartesian square to an open of the base, including
surjectivity over a subopen of the image. -/

namespace MumfordUpstream.CartesianAffineRefinement

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Set

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem exists_restrictCartesian {X Y S T : Scheme.{0}} {a : Y ⟶ X}
    {π : X ⟶ S} {ρ : Y ⟶ T} {g : T ⟶ S} (H : IsPullback a ρ π g) (V : S.Opens) :
    ∃ a' : (ρ ⁻¹ᵁ (g ⁻¹ᵁ V)).toScheme ⟶ (π ⁻¹ᵁ V).toScheme,
      IsPullback a' (ρ ∣_ (g ⁻¹ᵁ V)) (π ∣_ V) (g ∣_ V) ∧
      a' ≫ (π ⁻¹ᵁ V).ι = (ρ ⁻¹ᵁ (g ⁻¹ᵁ V)).ι ≫ a := by
  let T' := g ⁻¹ᵁ V
  let y := (ρ ⁻¹ᵁ T').ι
  let hB : (g ∣_ V) ≫ V.ι = T'.ι ≫ g := morphismRestrict_ι g V
  have hF : IsPullback (y ≫ a) (ρ ∣_ T') π ((g ∣_ V) ≫ V.ι) :=
    hB.symm ▸ (isPullback_morphismRestrict ρ T').flip.paste_horiz H
  let hR := (isPullback_morphismRestrict π V).flip
  have hEq : (y ≫ a) ≫ π = ((ρ ∣_ T') ≫ (g ∣_ V)) ≫ V.ι := by rw [hF.w,Category.assoc]
  exact ⟨hR.lift (y ≫ a) ((ρ ∣_ T') ≫ (g ∣_ V)) hEq, hF.of_right' hR, hR.lift_fst _ _ _⟩

theorem surjective_morphismRestrict_of_le_range {T S : Scheme.{0}} (g : T ⟶ S)
    (V : S.Opens) (hV : (V : Set S) ⊆ Set.range g) : Surjective (g ∣_ V) := by
  constructor
  intro z
  obtain ⟨t,ht⟩ := hV z.property
  let t' : (g ⁻¹ᵁ V).toScheme := ⟨t, by
    change g t ∈ V
    rw [ht]
    exact z.property⟩
  refine ⟨t',?_⟩
  apply Subtype.ext
  exact (congrArg (fun f : (g ⁻¹ᵁ V).toScheme ⟶ S => f t') (morphismRestrict_ι g V)).trans ht

theorem affine_preimage_of_affine_source {T S : Scheme.{0}} [IsAffine T] [S.IsSeparated]
    (g : T ⟶ S) (V : S.Opens) (hV : IsAffineOpen V) : IsAffine (g ⁻¹ᵁ V).toScheme := by
  let : IsAffineHom (g ≫ terminal.from S) := by rw [terminal.comp_from]; infer_instance
  let : IsSeparated (terminal.from S) := inferInstance
  let : IsAffineHom g := IsAffineHom.of_comp g (terminal.from S)
  exact hV.preimage g

#print axioms exists_restrictCartesian
#print axioms surjective_morphismRestrict_of_le_range

end
end MumfordUpstream.CartesianAffineRefinement
