import MumfordUpstream.CartierLogDenseRestriction
import MumfordUpstream.CubicWitnessGlobalLogForms
import MumfordUpstream.CubicWitnessModifiedAmbientVariety

/-! Restriction away from the exceptional divisor detects sections of the
actual logarithmic module on the compact witness modification. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev V := (M h₀ h₁ hA hdet D hD).toBase ⁻¹ᵁ witnessModelOutside

/-- The unchanged open of the compact modification is dense in its
actual integral total scheme. -/
theorem witnessCompactModification_outside_dense :
    Dense (V h₀ h₁ hA hdet D hD : Set (M h₀ h₁ hA hdet D hD).globalModel) := by
  let m := M h₀ h₁ hA hdet D hD
  let : IsIntegral m.globalModel := witnessModification_isIntegral h₀ h₁ hA hdet D hD
  apply (V h₀ h₁ hA hdet D hD).isOpen.dense
  let η : Spec (.of NewtonAmbientRing) := ⟨⊥, Ideal.isPrime_bot⟩
  have hOut : witnessFiniteAffineEmbedding η ∈ witnessModelOutside := by
    change witnessFiniteAffineEmbedding η ∉ witnessCompactPoints
    rintro ⟨j, hj⟩
    have he : witnessFinitePoint j = η := witnessFiniteAffineEmbedding.isOpenEmbedding.injective hj
    have hX : X (4 : Fin 5) ∈ (witnessFinitePoint j).asIdeal := by
      change eval (actualFramedCenter (witnessRows ℂ) 8 j) (X (4 : Fin 5)) = 0
      rw [eval_X]
      fin_cases j <;> rfl
    rw [he] at hX
    exact X_ne_zero (4 : Fin 5) hX
  let y : witnessModelOutside.toScheme := ⟨witnessFiniteAffineEmbedding η, hOut⟩
  refine ⟨m.outsideInclusion y, ?_⟩
  have h : m.toBase ⁻¹ᵁ m.outside = m.outsideInclusion.opensRange := by
    simpa only [Scheme.Opens.opensRange_ι] using m.outsideInclusion_preimage
  change m.outsideInclusion y ∈ m.toBase ⁻¹ᵁ m.outside
  rw [h]
  exact ⟨y, rfl⟩

private abbrev P (q : ℕ) := witnessCompactExceptionalLogForms h₀ h₁ hA hdet D hD q

/-- Two actual compact witness logarithmic sections agree if their
restrictions away from both centers agree. -/
theorem witnessCompactExceptionalLogForms_restrict_injective (q : ℕ)
    (U : (M h₀ h₁ hA hdet D hD).globalModel.Opens) :
    Function.Injective ((P h₀ h₁ hA hdet D hD q).val.map
      (homOfLE (inf_le_right : V h₀ h₁ hA hdet D hD ⊓ U ≤ U)).op) := by
  let m := M h₀ h₁ hA hdet D hD
  let Z : Over complexBase := Over.mk (m.toBase ≫ cubicAmbientToComplex)
  let : Smooth Z.hom := witnessModificationStructure_smooth h₀ h₁ hA hdet D hD
  let : IsIntegral Z.left := witnessModification_isIntegral h₀ h₁ hA hdet D hD
  let : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  exact cartierLogModule_restrict_injective Z
    (compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD).subschemeι q
    (witnessCompactExceptionalIdeal_isInvertible h₀ h₁ hA hdet D hD) _
    (witnessCompactModification_outside_dense h₀ h₁ hA hdet D hD) U

#print axioms witnessCompactModification_outside_dense
#print axioms witnessCompactExceptionalLogForms_restrict_injective

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
