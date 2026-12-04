import MumfordUpstream.IndependentPairingProduct
import MumfordUpstream.QuadraticCompanionDivisor
import MumfordUpstream.QuaternionLabelDivisor

/-! # Multiplying the five actual labelled polarization tensors -/

namespace Mumford.AllPowersPairings

open CategoryTheory Module OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed (abelianProduct)
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open WeightOne.CM EmbeddingDecomposition.CM EmbeddingHodgeType.CM
open Mumford.AbelianProducts Mumford.GeometricCorrespondences Mumford.PairingCycleConstruction
open Mumford.SlotInvariants Mumford.PairingEndomorphismTwists Mumford.PolarizationTensor
open Mumford.QuaternionHodgeStructure
open scoped TensorProduct

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {K : Type*} [Field K] [Algebra ℚ K]

abbrev ScalarH1Pair (A : AbelianVariety) :=
  K ⊗[ℚ] (A.variety.rationalCohomology 1 ⊗[ℚ] A.variety.rationalCohomology 1)

/-- The three sixfold tensors and the two copies of the elliptic tensor,
in the actual order of the factors of the cube. -/
def fiveInversePolarizations (B E : AbelianVariety)
    (u : Fin 3 → ScalarH1Pair (K := K) B) (v : ScalarH1Pair (K := K) E) (j : Fin 5) :
    ScalarH1Pair (K := K) (auxiliaryFactor B E j) := by
  classical
  unfold auxiliaryFactor
  split
  · rename_i h
    exact u ⟨j, h⟩
  · exact v

/-- Form the actual exterior cup on each square and multiply the classes
via the projections of the independent product. -/
def independentMixedPairingClass (B E : AbelianVariety) (n : ℕ)
    (u : Fin 3 → ScalarH1Pair (K := K) B) (v : ScalarH1Pair (K := K) E) :
    K ⊗[ℚ] (independentPairingProduct B E n).variety.rationalCohomology ((5 * (n + 1)) + 5 * (n + 1)) :=
  divisorCup K (independentPairingProduct B E n).variety (5 * (n + 1)) fun i =>
    let (j, k) := pairingIndices n i
    let A := auxiliaryFactor B E j
    (evenPullback (independentPairProjection B E n j k) 1).baseChange K
      ((mixedExternal A A).baseChange K (fiveInversePolarizations B E u v j))

/-- If each of the three sixfold tensors and the elliptic tensor is realized
by a divisor, every independent matching is realized by the same divisors
and the corresponding actual grouping into squares. -/
theorem pairingClass_from_five_inverse_polarizations (B E : AbelianVariety) (n : ℕ)
    (u : Fin 3 → ScalarH1Pair (K := K) B) (v : ScalarH1Pair (K := K) E)
    (hB : ∀ i, ∃ D : K ⊗[ℚ] RationalDimensionCycle (abelianProduct B B).variety 1,
      ((abelianProduct B B).variety.rationalCycleClass 1).baseChange K D = (mixedExternal B B).baseChange K (u i))
    (hE : ∃ D : K ⊗[ℚ] RationalDimensionCycle (abelianProduct E E).variety 1,
      ((abelianProduct E E).variety.rationalCycleClass 1).baseChange K D = (mixedExternal E E).baseChange K v) :
    ∃ D : ∀ j : Fin 5, Fin (n + 1) → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1,
      ∀ σ : SlotPerm (Fin 3) (Fin (n + 1)),
        ((evenPullback ((pairingSourceReindex B E n σ).hom ≫ (independentPairingIso B E n).hom)
          (5 * (n + 1))).baseChange K) (independentMixedPairingClass B E n u v) = pairingClass K B E n σ D := by
  have h (j : Fin 5) : ∃ D : K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1,
      ((pairingVariety B E j).rationalCycleClass 1).baseChange K D =
        (mixedExternal (auxiliaryFactor B E j) (auxiliaryFactor B E j)).baseChange K
          (fiveInversePolarizations B E u v j) := by
    fin_cases j
    · exact hB 0
    · exact hB 1
    · exact hB 2
    · exact hE
    · exact hE
  choose D hD using h
  let D' : ∀ j : Fin 5, Fin (n + 1) → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1 := fun j _ => D j
  refine ⟨D', fun σ => ?_⟩
  have he : independentMixedPairingClass B E n u v = independentPairingClass B E n K D' := by
    unfold independentMixedPairingClass independentPairingClass
    congr 1
    funext i
    rcases pairingIndices n i with ⟨j, k⟩
    simp only [D', hD]
  rw [he, pairingClass_pullback_independent]

/-- The labelled tensor on a sixfold square, in the scalar extension of
the middle degree-one-by-degree-one component. -/
def sixfoldLabelTensor {F : Type} [Field F] [NumberField F] [Algebra ℚ F]
    {H : WeightOneHodgeStructure (F × F)} (R : CMKnownResults.CM.HodgeRealization H)
    (π : CM.Polarization.WeightOnePolarization H) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ F) (σ : F →ₐ[ℚ] K) : ScalarH1Pair (K := K) R.abelianVariety :=
  let U := R.abelianVariety.variety.rationalCohomology 1
  let c := TensorProduct.AlgebraTensorModule.distribBaseChange ℚ K U U
  let z := TensorProduct.map R.comparison.toLinearMap R.comparison.toLinearMap
    (inverseTensor π.form π.nondegenerate)
  c.symm (TensorProduct.map (compositumBettiProjector H R b σ) LinearMap.id (c ((1 : K) ⊗ₜ[ℚ] z)))

/-- The trace-dual sum on the elliptic square, with the same coefficient
field as the sixfold pairing tensors. -/
def ellipticLabelTensor {M : Type} [Field M] [NumberField M] [Algebra ℚ M] [NumberField.IsCMField M]
    (ε : CM.TypeHodgeStructure.CMEmbeddingType M) (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ M) (σ : M →ₐ[ℚ] K) :
    ScalarH1Pair (K := K) R.abelianVariety :=
  let z := TensorProduct.map R.comparison.toLinearMap R.comparison.toLinearMap
    (inverseTensor ε.polarization.form ε.polarization.nondegenerate)
  ∑ i, σ (b i) ⊗ₜ[ℚ] TensorProduct.map (Mumford.QuadraticCompanion.bettiScalar ε R (b.traceDual i))
    LinearMap.id z

/-- The auxiliary abelian sixfold and the chosen quadratic companion
provide all five divisor tensors and the same source cup construction for
every independent matching. -/
theorem exists_pairing_class_from_labelled_mixed_tensors
    {F M : Type} [Field F] [NumberField F] [Algebra ℚ F]
    [Field M] [NumberField M] [Algebra ℚ M] [NumberField.IsCMField M]
    (hM : finrank ℚ M = 2) (holomorphicEmbedding : M →ₐ[ℚ] ℂ)
    (P Q : Emb F → Submodule ℂ (ℂ × ℂ)) (hc : ∀ σ, IsCompl (P σ) (Q σ))
    (hj : ∀ σ v, conjugateBinary v ∈ Q σ ↔ v ∈ P (conjugateEmbedding σ))
    (R : CMKnownResults.CM.HodgeRealization (hodgeStructure F P Q hc hj))
    (π : CM.Polarization.WeightOnePolarization (hodgeStructure F P Q hc hj))
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : Basis ι ℚ F) (d : Basis κ ℚ M) (labels : Fin 3 → F →ₐ[ℚ] K) (ellipticLabel : M →ₐ[ℚ] K)
    (n : ℕ) :
    let ε := Mumford.QuadraticCompanion.chosenType hM holomorphicEmbedding
    ∃ S : CMKnownResults.CM.HodgeRealization ε.hodgeStructure,
      S.abelianVariety.variety.complexDimension = 1 ∧
      let B := R.abelianVariety
      let E := S.abelianVariety
      let u := fun i => sixfoldLabelTensor R π b (labels i)
      let v := ellipticLabelTensor ε S d ellipticLabel
      ∃ D : ∀ j : Fin 5, Fin (n + 1) → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1,
        ∀ σ : SlotPerm (Fin 3) (Fin (n + 1)),
          ((evenPullback ((pairingSourceReindex B E n σ).hom ≫ (independentPairingIso B E n).hom)
            (5 * (n + 1))).baseChange K) (independentMixedPairingClass B E n u v) = pairingClass K B E n σ D := by
  dsimp only
  let ε := Mumford.QuadraticCompanion.chosenType hM holomorphicEmbedding
  obtain ⟨S, hS, hDiv⟩ := Mumford.QuadraticCompanion.exists_elliptic_with_label_divisors hM holomorphicEmbedding
  refine ⟨S, hS, pairingClass_from_five_inverse_polarizations R.abelianVariety S.abelianVariety n
    (fun j => sixfoldLabelTensor R π b (labels j)) (ellipticLabelTensor ε S d ellipticLabel) ?_ ?_⟩
  · intro i
    exact exists_compositum_label_divisor P Q hc hj R π b (labels i)
  · obtain ⟨D, hD⟩ := hDiv K d ellipticLabel
    refine ⟨D, ?_⟩
    simp only [ellipticLabelTensor, map_sum, LinearMap.baseChange_tmul]
    exact hD

#print axioms pairingClass_from_five_inverse_polarizations
#print axioms exists_pairing_class_from_labelled_mixed_tensors

end

end Mumford.AllPowersPairings
