import MumfordUpstream.ClosedSubschemeOffOpen
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.EtaleSmooth

/-! Identical closed pullbacks along an étale comparison have the same
smooth locus over the common base. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory Limits
open CubicAlgebraicDivisorOverlap
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.EtaleSmooth.EtaleSmoothLocus

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

theorem smoothLocus_of_equal_closed_pullback
    {T X₀ X₁ Y₀ Y₁ S : Scheme.{0}} [IsAffine S] [IsLocallyNoetherian S]
    (a₀ : T ⟶ Y₀) (a₁ : T ⟶ Y₁) (i₀ : X₀ ⟶ Y₀) (i₁ : X₁ ⟶ Y₁)
    (p₀ : Y₀ ⟶ S) (p₁ : Y₁ ⟶ S) [Etale a₀] [Etale a₁]
    [IsClosedImmersion i₀] [IsClosedImmersion i₁]
    [LocallyOfFiniteType (i₀ ≫ p₀)] [LocallyOfFiniteType (i₁ ≫ p₁)]
    (hK : i₀.ker.comap a₀ = i₁.ker.comap a₁)
    (hS : a₀ ≫ p₀ = a₁ ≫ p₁) :
    ∃ q : pullback a₀ i₀ ⟶ X₁, Etale q ∧
      q ≫ i₁ = pullback.fst a₀ i₀ ≫ a₁ ∧
      q ≫ i₁ ≫ p₁ = pullback.snd a₀ i₀ ≫ i₀ ≫ p₀ ∧
      (∀ x : ↥(pullback a₀ i₀ : Scheme.{0}), pullback.snd a₀ i₀ x ∈ (i₀ ≫ p₀).smoothLocus ↔
        q x ∈ (i₁ ≫ p₁).smoothLocus) := by
  let j₀ := pullback.fst a₀ i₀
  let j₁ := pullback.fst a₁ i₁
  have hJ : j₀.ker = j₁.ker := by
    change (pullback.fst a₀ i₀).ker = (pullback.fst a₁ i₁).ker
    rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, hK]
  let E := closedImmersionsIso_of_sameKernel j₀ j₁ hJ
  have hE : E.hom ≫ j₁ = j₀ := closedImmersionsIso_of_sameKernel_hom_inclusion _ _ _
  let q := E.hom ≫ pullback.snd a₁ i₁
  let : Etale q := inferInstanceAs (Etale (E.hom ≫ pullback.snd a₁ i₁))
  let u := pullback.snd a₀ i₀
  have hu₁ : pullback.snd a₁ i₁ ≫ i₁ = j₁ ≫ a₁ := (pullback.condition (f := a₁) (g := i₁)).symm
  have hu₀ : u ≫ i₀ = j₀ ≫ a₀ := (pullback.condition (f := a₀) (g := i₀)).symm
  have hn : q ≫ i₁ = j₀ ≫ a₁ := by
    change (E.hom ≫ pullback.snd a₁ i₁) ≫ i₁ = _
    rw [Category.assoc, hu₁, ← Category.assoc, hE]
  have hv : q ≫ i₁ ≫ p₁ = u ≫ i₀ ≫ p₀ := by
    rw [← Category.assoc q, hn, Category.assoc, ← hS, ← Category.assoc, ← hu₀, Category.assoc]
  refine ⟨q, inferInstance, hn, hv, ?_⟩
  intro x
  change x ∈ u ⁻¹ᵁ (i₀ ≫ p₀).smoothLocus ↔ x ∈ q ⁻¹ᵁ (i₁ ≫ p₁).smoothLocus
  rw [preimage_smoothLocus_eq u (i₀ ≫ p₀), preimage_smoothLocus_eq q (i₁ ≫ p₁)]
  simp only [hv]

#print axioms smoothLocus_of_equal_closed_pullback

end

end MumfordUpstream
