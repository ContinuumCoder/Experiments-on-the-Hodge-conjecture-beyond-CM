import MumfordUpstream.QuaternionLabelDivisorCoordinates
import MumfordUpstream.NativeMarkedAuxiliaryWords
import MumfordUpstream.QuaternionLabelNormalization
import MumfordUpstream.FourSlotCoefficientEvaluation
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # The actual sixfold polarizations in the marked word bases -/

namespace Mumford.QuaternionHodgeStructure

open Module OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed (abelianProduct)
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open WeightOne.CM EmbeddingHodgeType.CM Mumford.BalancedInvariants Mumford.Contractions
open Mumford.AllPowersPairings Mumford.PairingEndomorphismTwists
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096

/-- A tensor in two split Betti spaces is determined by its pair of
embedding coordinates. -/
theorem tensor_eq_of_pi_projections {K I V W : Type*} [Field K] [Fintype I]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] (I → W)) (x y : V ⊗[K] V)
    (h : ∀ i j, TensorProduct.map ((LinearMap.proj i).comp e.toLinearMap)
      ((LinearMap.proj j).comp e.toLinearMap) x = TensorProduct.map ((LinearMap.proj i).comp e.toLinearMap)
        ((LinearMap.proj j).comp e.toLinearMap) y) : x = y := by
  classical
  let f := (TensorProduct.congr e e).trans
    ((TensorProduct.piLeft K (I → W) (fun _ : I => W)).trans
      (LinearEquiv.piCongrRight fun _ : I => TensorProduct.piRight K K W (fun _ : I => W)))
  apply f.injective
  funext i j
  have hf (z : V ⊗[K] V) : f z i j = TensorProduct.map ((LinearMap.proj i).comp e.toLinearMap)
      ((LinearMap.proj j).comp e.toLinearMap) z := by
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => simp only [map_add, Pi.add_apply, hz, hz']
    | tmul v w => simp [f, TensorProduct.piLeft]
  rw [hf, hf, h]

variable {E : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]

/-- The negative quaternion basis on the actual second embedding. -/
def markedNegativeSixfold (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) (τ : Emb E) (b : E) (j : Fin 2) :
    Complexification (B.abelianVariety.variety.rationalCohomology 1) :=
  if j = 0 then (τ b)⁻¹ • markedSixfoldEigenvector H B τ 1 else markedSixfoldEigenvector H B τ 0

open Classical in
private theorem markedSixfold_projection (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) (σ τ : Emb E) (j : Fin 2) :
    realizationCoordinateEquiv H B (markedSixfoldEigenvector H B σ j) τ =
      if τ = σ then standardVector j else 0 := by
  classical
  rw [realizationCoordinateEquiv_apply, markedSixfoldEigenvector_coordinates, Pi.single_apply]
  by_cases h : τ = σ
  · simp only [h, ite_true]
    fin_cases j
    · change Basis.finTwoProd ℂ 0 = standardVector 0
      rw [Basis.finTwoProd_zero]
      rfl
    · change Basis.finTwoProd ℂ 1 = standardVector 1
      rw [Basis.finTwoProd_one]
      rfl
  · simp only [h, ite_false]

open Classical in
private theorem markedNegativeSixfold_projection (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) (τ υ : Emb E) (b : E) (j : Fin 2) :
    realizationCoordinateEquiv H B (markedNegativeSixfold H B τ b j) υ =
      if υ = τ then negativeQuaternionVector (τ b) j else 0 := by
  classical
  by_cases h : υ = τ <;> fin_cases j <;>
    simp [markedNegativeSixfold, map_smul, Pi.smul_apply, markedSixfold_projection,
      h, standardVector, negativeQuaternionVector, smul_eq_mul]

open Classical in
/-- On the actual sixfold square the two nonzero entries of the mixed
divisor are the two signed contractions of the prescribed quaternion
vectors. The assertion concerns the whole cycle class. -/
theorem exists_normalized_sixfold_label_divisor
    (P Q : Emb E → Submodule ℂ (ℂ × ℂ)) (hc : ∀ σ, IsCompl (P σ) (Q σ))
    (hj : ∀ σ v, conjugateBinary v ∈ Q σ ↔ v ∈ P (conjugateEmbedding σ))
    (B : CMKnownResults.CM.HodgeRealization (hodgeStructure E P Q hc hj))
    (π : CM.Polarization.WeightOnePolarization (hodgeStructure E P Q hc hj))
    (b ξ : E) (hb : b ≠ 0) (hξ : ξ ≠ 0) (hπ : π.form = traceBinary E ξ (-(b * ξ)))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (t : Basis ι ℚ E) (σ : Emb E) :
    let A := B.abelianVariety
    let τ := conjugateEmbedding σ
    ∃ D : ℂ ⊗[ℚ] RationalDimensionCycle (abelianProduct A A).variety 1,
      ((abelianProduct A A).variety.rationalCycleClass 1).baseChange ℂ D =
        (mixedExternal A A).baseChange ℂ (∑ a : Fin 2 × Fin 2,
          ((τ ξ)⁻¹ * omega (standardVector a.1) (standardVector a.2)) • coefficientPair ℂ
            (markedSixfoldEigenvector _ B σ a.1) (markedNegativeSixfold _ B τ b a.2)) := by
  dsimp only
  classical
  let H := hodgeStructure E P Q hc hj
  let A := B.abelianVariety
  let U := A.variety.rationalCohomology 1
  let e := realizationCoordinateEquiv H B
  let τ := conjugateEmbedding σ
  let d := (τ ξ)⁻¹
  let X := ∑ a : Fin 2 × Fin 2, (d * omega (standardVector a.1) (standardVector a.2)) •
    coefficientPair ℂ (markedSixfoldEigenvector H B σ a.1) (markedNegativeSixfold H B τ b a.2)
  let F := TensorProduct.AlgebraTensorModule.distribBaseChange ℚ ℂ U U
  obtain ⟨D, hD, hcoord⟩ := exists_label_divisor_with_conjugate_coordinates_and_middle_tensor
    P Q hc hj B π ξ (-(b * ξ)) hξ (neg_ne_zero.mpr (mul_ne_zero hb hξ)) hπ t σ
  refine ⟨D, hD.trans ?_⟩
  apply congrArg ((mixedExternal A A).baseChange ℂ)
  apply F.injective
  apply tensor_eq_of_pi_projections e
  intro ρ υ
  have hsplit : (mixedKunnethProjection A A).comp (mixedExternal A A) = LinearMap.id :=
    LinearMap.ext (mixedKunnethProjection_externalCup A A)
  have hsplit' := congrArg (LinearMap.baseChange ℂ) hsplit
  simp only [LinearMap.baseChange_comp, LinearMap.baseChange_id] at hsplit'
  have hmid : ((mixedKunnethProjection A A).baseChange ℂ)
      (((abelianProduct A A).variety.rationalCycleClass 1).baseChange ℂ D) = sixfoldLabelTensor B π t σ := by
    rw [hD]
    exact LinearMap.congr_fun hsplit' _
  have he : TensorProduct.map ((LinearMap.proj ρ).comp e.toLinearMap) ((LinearMap.proj υ).comp e.toLinearMap)
        (F (sixfoldLabelTensor B π t σ)) = divisorEmbeddingComponent H B D ρ υ := by
    rw [← hmid]
    rfl
  rw [he, hcoord ρ υ]
  change _ = TensorProduct.map ((LinearMap.proj ρ).comp e.toLinearMap)
    ((LinearMap.proj υ).comp e.toLinearMap) (F X)
  have hF (x y : Complexification U) : F (coefficientPair ℂ (X := A.variety) (Y := A.variety)
      (p := 1) (q := 1) x y) = x ⊗ₜ[ℂ] y := coefficientPair_unpack ℂ x y
  simp only [X, map_sum, map_smul, hF,
    TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe, e,
    markedSixfold_projection, markedNegativeSixfold_projection]
  by_cases hρ : σ = ρ
  · subst ρ
    by_cases hυ : υ = τ
    · subst υ
      simp only [τ, conjugateEmbedding_involutive, and_self, ite_true, map_neg, map_mul]
      exact inverseTraceBlock_eq_omega (τ b) (τ ξ)
    · have h : σ ≠ conjugateEmbedding υ := by
        intro hh
        apply hυ
        change υ = conjugateEmbedding σ
        rw [hh, conjugateEmbedding_involutive]
      simp only [true_and, h, hυ, ite_false, ite_true, TensorProduct.tmul_zero, smul_zero, Finset.sum_const_zero]
  · simp only [hρ, Ne.symm hρ, false_and, ite_false, TensorProduct.zero_tmul, smul_zero, Finset.sum_const_zero]

#print axioms exists_normalized_sixfold_label_divisor

end

end Mumford.QuaternionHodgeStructure
