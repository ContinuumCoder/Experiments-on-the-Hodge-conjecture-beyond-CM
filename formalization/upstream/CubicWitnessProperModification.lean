import MumfordUpstream.CubicWitnessClosedCenter
import Mumford.CubicSupportedModification

/-! The two center ideals give one proper modification of the actual
compact ambient space, unchanged away from the two original points. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MvPolynomial
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open CubicAlgebraicAmbient
open OAI.AlgebraicGeometry.Resolution.Blowups
open OAI.AlgebraicGeometry.Resolution.Blowups.Affine.BlowupComplement.Construction

noncomputable section
set_option maxHeartbeats 7300000
set_option backward.isDefEq.respectTransparency false

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ)

theorem witnessAffineCenterUnion_zeroLocus (hD : ∀ j i, (D j i).IsHomogeneous 2) :
    PrimeSpectrum.zeroLocus (witnessAffineCenterUnion h₀ h₁ hA hdet D : Set NewtonAmbientRing) =
      Set.range witnessFinitePoint := by
  ext x
  change witnessAffineCenterUnion h₀ h₁ hA hdet D ≤ x.asIdeal ↔ _
  constructor
  · intro hx
    have hEq (j : Fin 2) (hI : witnessAffineCenter h₀ h₁ hA hdet j (D j) ≤ x.asIdeal) :
        x = witnessFinitePoint j := by
      have h := Ideal.radical_mono hI
      rw [witnessAffineCenter_radical h₀ h₁ hA hdet j (D j) (hD j),x.isPrime.radical] at h
      apply PrimeSpectrum.ext
      exact (Ideal.IsMaximal.eq_of_le (witnessFinitePoint_maximal j) x.isPrime.ne_top h).symm
    rcases x.isPrime.inf_le.mp hx with h | h
    · exact ⟨0,(hEq 0 h).symm⟩
    · exact ⟨1,(hEq 1 h).symm⟩
  · rintro ⟨j,rfl⟩
    have hI : witnessAffineCenter h₀ h₁ hA hdet j (D j) ≤ (witnessFinitePoint j).asIdeal := by
      have hR := Ideal.le_radical (I := witnessAffineCenter h₀ h₁ hA hdet j (D j))
      rw [witnessAffineCenter_radical h₀ h₁ hA hdet j (D j) (hD j)] at hR
      exact hR
    apply le_trans _ hI
    fin_cases j
    · exact inf_le_left
    · exact inf_le_right

def witnessModelOutside : cubicAmbientScheme.Opens :=
  ⟨witnessCompactPointsᶜ, witnessCompactPoints_closed.isOpen_compl⟩

private theorem witnessAffineOutside (hD : ∀ j i, (D j i).IsHomogeneous 2) :
    witnessFiniteAffineEmbedding ⁻¹ᵁ witnessModelOutside =
      affineCenterComplement (witnessAffineCenterUnion h₀ h₁ hA hdet D) := by
  ext x
  change (¬ ∃ j, witnessFiniteAffineEmbedding (witnessFinitePoint j) = witnessFiniteAffineEmbedding x) ↔
    x ∉ PrimeSpectrum.zeroLocus (witnessAffineCenterUnion h₀ h₁ hA hdet D : Set NewtonAmbientRing)
  rw [witnessAffineCenterUnion_zeroLocus h₀ h₁ hA hdet D hD]
  exact not_congr ⟨fun ⟨j,hj⟩ => ⟨j,witnessFiniteAffineEmbedding.isOpenEmbedding.injective hj⟩,
    fun ⟨j,hj⟩ => ⟨j,congrArg witnessFiniteAffineEmbedding hj⟩⟩

theorem witnessFiniteAffineEmbedding_outside (hD : ∀ j i, (D j i).IsHomogeneous 2) :
    witnessFiniteAffineEmbedding ⁻¹ᵁ witnessModelOutside =
      affineCenterComplement (witnessAffineCenterUnion h₀ h₁ hA hdet D) :=
  witnessAffineOutside h₀ h₁ hA hdet D hD

def witnessCompactModification (hD : ∀ j i, (D j i).IsHomogeneous 2) : OpenModification cubicAmbientScheme where
  baseOpen := Spec (CommRingCat.of NewtonAmbientRing)
  localModel := ReesGrading.Construction.affineBlowup (witnessAffineCenterUnion h₀ h₁ hA hdet D)
  baseInclusion := witnessFiniteAffineEmbedding
  localMap := ReesGrading.Construction.affineBlowupToSpec (witnessAffineCenterUnion h₀ h₁ hA hdet D)
  outside := witnessModelOutside
  baseInclusion_open := inferInstance
  cover := by
    apply top_unique
    intro x _
    by_cases h : x ∈ witnessCompactPoints
    · obtain ⟨j,rfl⟩ := h
      exact Or.inl ⟨witnessFinitePoint j,rfl⟩
    · exact Or.inr h
  overlap_iso := by
    rw [witnessAffineOutside h₀ h₁ hA hdet D hD]
    exact affineBlowup_centerComplement_isIso _

instance witnessCompactModification_proper (hD : ∀ j i, (D j i).IsHomogeneous 2) :
    IsProper (witnessCompactModification h₀ h₁ hA hdet D hD).toBase := by
  let M := witnessCompactModification h₀ h₁ hA hdet D hD
  have h : IsProper M.localMap := inferInstanceAs
    (IsProper (ReesGrading.Construction.affineBlowupToSpec (witnessAffineCenterUnion h₀ h₁ hA hdet D)))
  exact OpenModification.toBase_isProper M

#print axioms witnessCompactModification_proper

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
