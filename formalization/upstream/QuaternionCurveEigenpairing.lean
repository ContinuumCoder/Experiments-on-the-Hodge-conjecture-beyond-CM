import MumfordUpstream.QuaternionPeriods
import MumfordUpstream.NativeMarkedAuxiliaryWords
import MumfordUpstream.QuaternionPairing
import MumfordUpstream.BettiPushforward

/-! The native curve pairing on the prescribed auxiliary eigenvectors. -/

namespace Mumford.QuaternionHodgeStructure

open CategoryTheory Module
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open WeightOne.CM EmbeddingDecomposition.CM EmbeddingHodgeType.CM Mumford.Betti
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

variable {E : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]

private abbrev H (m : MarkedPeriod E) :=
  hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem

private theorem markedSixfoldEigenvector_eq_embeddingInclusion
    (m : MarkedPeriod E) (B : CMKnownResults.CM.HodgeRealization (H m))
    (σ : Emb E) (i : Fin 2) :
    markedSixfoldEigenvector (H m) B σ i = (B.comparison.baseChange ℚ ℂ _ _)
      (embeddingInclusion E σ (Basis.finTwoProd ℂ i)) := by
  classical
  change ((B.comparison.baseChange ℚ ℂ _ _).symm.trans (coordinates E)).symm _ =
    (B.comparison.baseChange ℚ ℂ _ _) (embeddingInclusion E σ (Basis.finTwoProd ℂ i))
  rfl

private theorem baseChange_pairing_eq_scaled {U V : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V]
    (P : LinearMap.BilinForm ℚ U) (Q : LinearMap.BilinForm ℚ V) (f : U →ₗ[ℚ] V)
    (c : ℚ) (h : ∀ x y, Q (f x) (f y) = c * P x y) (x y : Complexification U) :
    LinearMap.BilinForm.baseChange ℂ Q (f.baseChange ℂ x) (f.baseChange ℂ y) =
      (c : ℂ) * LinearMap.BilinForm.baseChange ℂ P x y := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz, mul_add]
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz, mul_add]
    | tmul b y =>
      change _ = algebraMap ℚ ℂ c * _
      simp only [LinearMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul, h, Algebra.smul_def,
        map_mul]
      ring

open Classical in
/-- The two conjugate-coordinate pairings of each binary factor survive
on the original compact curve. All unmatched embeddings or binary
indices pair to zero. -/
theorem markedSixfoldCurvePullback_eigenpairing (m : MarkedPeriod E)
    (B : CMKnownResults.CM.HodgeRealization (H m)) (C : Variety) (hC : C.complexDimension = 1)
    (g : C.toOver ⟶ B.abelianVariety.toOver) (c : ℚ)
    (hg : ∀ x y, pairing C 1 1 (by rw [hC]) (pullback g 1 (B.comparison x))
      (pullback g 1 (B.comparison y)) = c * m.auxiliaryTracePolarization.form x y)
    (σ τ : Emb E) (i j : Fin 2) :
    LinearMap.BilinForm.baseChange ℂ (pairingLinear C 1 1 (by rw [hC]))
      ((pullback g 1).baseChange ℂ (markedSixfoldEigenvector (H m) B σ i))
      ((pullback g 1).baseChange ℂ (markedSixfoldEigenvector (H m) B τ j)) =
      if σ = conjugateEmbedding τ ∧ i = j then (c : ℂ) * (if j = 0 then τ m.ξ else τ m.η)
      else 0 := by
  classical
  let f := (pullback g 1).comp B.comparison.toLinearMap
  let Q := pairingLinear C 1 1 (by rw [hC])
  let x := embeddingInclusion E σ (Basis.finTwoProd ℂ i)
  let y := embeddingInclusion E τ (Basis.finTwoProd ℂ j)
  have hf := baseChange_pairing_eq_scaled m.auxiliaryTracePolarization.form Q f c hg x y
  have hcomp (z : Complexification (E × E)) :
      (pullback g 1).baseChange ℂ (B.comparison.toLinearMap.baseChange ℂ z) =
        f.baseChange ℂ z := by
    dsimp only [f]
    rw [LinearMap.baseChange_comp]
    rfl
  rw [markedSixfoldEigenvector_eq_embeddingInclusion, markedSixfoldEigenvector_eq_embeddingInclusion]
  change LinearMap.BilinForm.baseChange ℂ Q
    ((pullback g 1).baseChange ℂ (B.comparison.toLinearMap.baseChange ℂ x))
    ((pullback g 1).baseChange ℂ (B.comparison.toLinearMap.baseChange ℂ y)) = _
  rw [hcomp,hcomp,hf,
    m.auxiliaryTracePolarization_form]
  change (c : ℂ) * LinearMap.BilinForm.baseChange ℂ (traceBinary E m.ξ m.η)
    (embeddingInclusion E σ (Basis.finTwoProd ℂ i)) (embeddingInclusion E τ (Basis.finTwoProd ℂ j)) = _
  rw [traceBinary_embedding_pairing]
  by_cases h : σ = conjugateEmbedding τ
  · fin_cases i <;> fin_cases j <;> simp [h, Basis.finTwoProd]
  · simp [h]

/-- The determinant conditions needed for the two diagonal entries are
already part of the original marked period. -/
theorem markedSixfoldTraceBinary_entry_ne_zero (m : MarkedPeriod E) (τ : Emb E) (j : Fin 2) :
    (if j = 0 then τ m.ξ else τ m.η) ≠ 0 := by
  have hξ : m.ξ ≠ 0 := by
    intro h
    simpa [h] using m.opposite_signs
  have hη : m.η ≠ 0 := by
    intro h
    simpa [h] using m.opposite_signs
  fin_cases j <;> simp [hξ, hη]

#print axioms markedSixfoldCurvePullback_eigenpairing
#print axioms markedSixfoldTraceBinary_entry_ne_zero

end

end Mumford.QuaternionHodgeStructure
