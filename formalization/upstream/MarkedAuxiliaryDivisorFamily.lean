import MumfordUpstream.EllipticMarkedLabelDivisor
import MumfordUpstream.FourSlotNormalizedTensor

/-! # The five labelled divisor classes on the marked auxiliary product -/

namespace Mumford.QuaternionHodgeStructure

open Module OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open WeightOne.CM EmbeddingHodgeType.CM
open Mumford.AbelianProducts Mumford.AllPowersPairings Mumford.PairingCycleConstruction Mumford.PairingEndomorphismTwists
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {E L : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Field L] [NumberField L] [Algebra ℚ L] [NumberField.IsCMField L]

/-- The negative degree-one classes use the conjugate embeddings and
the inverse quaternion gauge on the three sixfold factors. -/
def markedNegativeAuxiliarySlotFamily (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) (labels : Fin 3 → Emb E) (b : E)
    (ε : TypeHodgeStructure.CMEmbeddingType L) (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (τ : L →ₐ[ℚ] ℂ) (j : Fin 5) :
    Fin 2 → Complexification (((auxiliaryFactor B.abelianVariety R.abelianVariety j).variety).rationalCohomology 1) := by
  refine Fin.cases ?_ (fun j => ?_) j
  · exact markedNegativeSixfold H B (conjugateEmbedding (labels 0)) b
  refine Fin.cases ?_ (fun j => ?_) j
  · exact markedNegativeSixfold H B (conjugateEmbedding (labels 1)) b
  refine Fin.cases ?_ (fun j => ?_) j
  · exact markedNegativeSixfold H B (conjugateEmbedding (labels 2)) b
  · refine Fin.cases (fun _ => markedEllipticEigenvector ε R τ 1) (fun j => ?_) j
    exact Fin.cases (fun _ => markedEllipticEigenvector ε R τ 1) (fun j => j.elim0) j

/-- The genuine sixfold and elliptic divisors realize the five local
pairing tensors needed for every four-slot matching. -/
theorem marked_auxiliary_divisor_family
    (P Q : Emb E → Submodule ℂ (ℂ × ℂ)) (hc : ∀ σ, IsCompl (P σ) (Q σ))
    (hj : ∀ σ v, conjugateBinary v ∈ Q σ ↔ v ∈ P (conjugateEmbedding σ))
    (B : CMKnownResults.CM.HodgeRealization (hodgeStructure E P Q hc hj))
    (π : CM.Polarization.WeightOnePolarization (hodgeStructure E P Q hc hj))
    (b ξ : E) (hb : b ≠ 0) (hξ : ξ ≠ 0) (hπ : π.form = traceBinary E ξ (-(b * ξ)))
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (t : Basis ι ℚ E) (a : Basis κ ℚ L) (labels : Fin 3 → Emb E)
    (ε : TypeHodgeStructure.CMEmbeddingType L) (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (τ : L →ₐ[ℚ] ℂ) :
    let H := hodgeStructure E P Q hc hj
    let A := B.abelianVariety
    let E₀ := R.abelianVariety
    let x := markedAuxiliarySlotFamily H B labels ε R τ
    let y := markedNegativeAuxiliarySlotFamily H B labels b ε R τ
    let c (j : Fin 3) := ((conjugateEmbedding (labels j)) ξ)⁻¹
    let r (_ : Fin 2) := ((conjugateEmbedding τ) ε.imaginaryElement)⁻¹
    (∀ j, c j ≠ 0) ∧ (∀ j, r j ≠ 0) ∧
    ∀ j : Fin 5, ∃ D : ℂ ⊗[ℚ] RationalDimensionCycle (pairingVariety A E₀ j) 1,
      ((pairingVariety A E₀ j).rationalCycleClass 1).baseChange ℂ D =
        (mixedExternal (auxiliaryFactor A E₀ j) (auxiliaryFactor A E₀ j)).baseChange ℂ
          (normalizedSlotTensor ℂ A E₀ x y c r j) := by
  dsimp only
  obtain ⟨D, hD⟩ := Mumford.QuadraticCompanion.marked_elliptic_label_divisor_on_realization ε R τ a
  refine ⟨fun j => inv_ne_zero ((map_ne_zero (conjugateEmbedding (labels j))).mpr hξ),
    fun _ => inv_ne_zero ((map_ne_zero (conjugateEmbedding τ)).mpr ε.imaginaryElement_ne_zero), ?_⟩
  intro j
  refine Fin.addCases (m := 3) (n := 2) (fun i => ?_) (fun i => ?_) j
  · rw [normalizedSlotTensor_standard]
    have h (l : Fin 3) := exists_normalized_sixfold_label_divisor P Q hc hj B π b ξ hb hξ hπ t (labels l)
    fin_cases i
    · exact h 0
    · exact h 1
    · exact h 2
  · rw [normalizedSlotTensor_elliptic]
    fin_cases i <;> exact ⟨D, hD⟩

#print axioms marked_auxiliary_divisor_family

end

end Mumford.QuaternionHodgeStructure
