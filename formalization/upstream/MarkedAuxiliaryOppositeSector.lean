import MumfordUpstream.MarkedAuxiliaryDivisorFamily
import MumfordUpstream.NativeAuxiliaryWordConjugation
import MumfordUpstream.MumfordNativeQuaternionGauge

/-! The opposite word used by the actual marked divisors is the conjugate
word in the inverse quaternion gauge. -/

namespace Mumford.QuaternionHodgeStructure

open OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open Module
open WeightOne.CM EmbeddingHodgeType.CM ScalarDescent.CM
open Mumford.AbelianProducts Mumford.QuaternionTriple
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

private abbrev conj : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
private abbrev reg {W : Type*} [AddCommGroup W] [Module ℚ W] := scalarConjugate ℚ ℂ W conj

variable {E L : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Field L] [NumberField L] [Algebra ℚ L] [NumberField.IsCMField L]

private theorem markedNegativeSixfold_conjugate (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) (τ : Emb E) (b : E)
    (hb : (conjugateEmbedding τ) b = τ b) (j : Fin 2) :
    markedNegativeSixfold H B (conjugateEmbedding τ) b j =
      (if j = 0 then (τ b)⁻¹ else 1) • reg (markedSixfoldEigenvector H B τ (Equiv.swap 0 1 j)) := by
  rw [markedSixfoldEigenvector_conjugate]
  fin_cases j <;> simp [markedNegativeSixfold, hb]

/-- The opposite word of the five labelled divisors is computed in the
actual degree-five Betti cohomology of the auxiliary product. -/
theorem markedAuxiliary_opposite_word (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) (labels : Fin 3 → Emb E) (b : E)
    (hb : ∀ i, (conjugateEmbedding (labels i)) b = labels i b)
    (ε : TypeHodgeStructure.CMEmbeddingType L) (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (τ : L →ₐ[ℚ] ℂ) (w : Word) :
    let A := auxiliaryFactor B.abelianVariety R.abelianVariety
    let vPlus (u : Word) (j : Fin 5) := markedAuxiliarySlotFamily H B labels ε R τ j (Fin.append u (fun _ : Fin 2 => 0) j)
    let vMinus (u : Word) (j : Fin 5) := markedNegativeAuxiliarySlotFamily H B labels b ε R τ j
      (Fin.append u (fun _ : Fin 2 => 0) j)
    nativeH1ProductClass ℂ 4 A (vMinus w) =
      (weight (fun i => labels i b) w)⁻¹ • reg (nativeH1ProductClass ℂ 4 A (vPlus (complement w))) := by
  let A := auxiliaryFactor B.abelianVariety R.abelianVariety
  let vPlus (u : Word) (j : Fin 5) := markedAuxiliarySlotFamily H B labels ε R τ j (Fin.append u (fun _ : Fin 2 => 0) j)
  let vMinus (u : Word) (j : Fin 5) := markedNegativeAuxiliarySlotFamily H B labels b ε R τ j
    (Fin.append u (fun _ : Fin 2 => 0) j)
  change nativeH1ProductClass ℂ 4 A (vMinus w) =
    (weight (fun i => labels i b) w)⁻¹ • reg (nativeH1ProductClass ℂ 4 A (vPlus (complement w)))
  refine native_auxiliary_negative_word A (fun i => labels i b) vPlus vMinus w conj ?_
  intro j
  fin_cases j
  · change markedNegativeSixfold H B (conjugateEmbedding (labels 0)) b (w 0) =
      (if w 0 = 0 then (labels 0 b)⁻¹ else 1) • reg (markedSixfoldEigenvector H B (labels 0) (complement w 0))
    exact markedNegativeSixfold_conjugate H B (labels 0) b (hb 0) (w 0)
  · change markedNegativeSixfold H B (conjugateEmbedding (labels 1)) b (w 1) =
      (if w 1 = 0 then (labels 1 b)⁻¹ else 1) • reg (markedSixfoldEigenvector H B (labels 1) (complement w 1))
    exact markedNegativeSixfold_conjugate H B (labels 1) b (hb 1) (w 1)
  · change markedNegativeSixfold H B (conjugateEmbedding (labels 2)) b (w 2) =
      (if w 2 = 0 then (labels 2 b)⁻¹ else 1) • reg (markedSixfoldEigenvector H B (labels 2) (complement w 2))
    exact markedNegativeSixfold_conjugate H B (labels 2) b (hb 2) (w 2)
  · change markedEllipticEigenvector ε R τ 1 = (1 : ℂ) • reg (markedEllipticEigenvector ε R τ 0)
    rw [one_smul, markedEllipticEigenvector_conjugate_zero]
  · change markedEllipticEigenvector ε R τ 1 = (1 : ℂ) • reg (markedEllipticEigenvector ε R τ 0)
    rw [one_smul, markedEllipticEigenvector_conjugate_zero]

#print axioms markedAuxiliary_opposite_word

/-- A single rational comparison on the marked positive words already
determines the comparison on the inverse-gauged opposite words. -/
theorem markedAuxiliary_opposite_map {V : Type*} [AddCommGroup V] [Module ℚ V]
    (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) (labels : Fin 3 → Emb E) (b : E)
    (hb : ∀ i, (conjugateEmbedding (labels i)) b = labels i b)
    (ε : TypeHodgeStructure.CMEmbeddingType L) (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (τ : L →ₐ[ℚ] ℂ) (d : Basis Word ℂ (ℂ ⊗[ℚ] V)) (n s : ℂ)
    (hb₀ : ∀ i, labels i b ≠ 0)
    (hConj : ∀ x, d.equivFun (reg x) = n⁻¹ • Mumford.QuaternionMatrixDescent.quadraticOperator
      conj.toRingEquiv (fun i => labels i b) (d.equivFun x))
    (T : (auxiliaryProduct B.abelianVariety R.abelianVariety).variety.rationalCohomology 5 →ₗ[ℚ] V)
    (hPositive : ∀ w,
      T.baseChange ℂ (nativeH1ProductClass ℂ 4 (auxiliaryFactor B.abelianVariety R.abelianVariety)
        (fun j => markedAuxiliarySlotFamily H B labels ε R τ j (Fin.append w (fun _ : Fin 2 => 0) j))) = s • d w)
    (w : Word) :
    T.baseChange ℂ (nativeH1ProductClass ℂ 4 (auxiliaryFactor B.abelianVariety R.abelianVariety)
      (fun j => markedNegativeAuxiliarySlotFamily H B labels b ε R τ j (Fin.append w (fun _ : Fin 2 => 0) j))) =
      (conj s * n⁻¹) • d w := by
  have h := markedAuxiliary_opposite_word H B labels b hb ε R τ w
  dsimp only at h
  rw [h]
  exact Mumford.AbelianPowerHodge.rational_map_cancel_negativeGauge T d (fun i => labels i b) hb₀ n s
    hConj (fun u => nativeH1ProductClass ℂ 4 _ (fun j =>
      markedAuxiliarySlotFamily H B labels ε R τ j (Fin.append u (fun _ : Fin 2 => 0) j))) hPositive w

#print axioms markedAuxiliary_opposite_map

end

end Mumford.QuaternionHodgeStructure
