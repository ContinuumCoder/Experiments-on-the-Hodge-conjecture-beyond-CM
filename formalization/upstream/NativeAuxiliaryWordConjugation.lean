import MumfordUpstream.NativeMarkedAuxiliaryWords
import Mumford.QuaternionTriple
import OAI.AlgebraicGeometry.ComplexMultiplication.ScalarDescent

/-! Rational coefficient conjugation commutes with the actual Betti cup
and exchanges the marked embedding coordinates. -/

namespace Mumford.AbelianProducts

open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.ScalarDescent.CM
open Mumford.GeometricCorrespondences
open Mumford.QuaternionTriple
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2100000

private abbrev reg (σ : ℂ ≃ₐ[ℚ] ℂ) {W : Type*} [AddCommGroup W] [Module ℚ W] := scalarConjugate ℚ ℂ W σ

private theorem nativeExternalCup_conjugate (σ : ℂ ≃ₐ[ℚ] ℂ) (X Y : Variety) (p q : ℕ)
    (a : ℂ ⊗[ℚ] X.rationalCohomology p) (b : ℂ ⊗[ℚ] Y.rationalCohomology q) :
    reg σ (coefficientNativeExternalCup ℂ X Y p q a b) =
      coefficientNativeExternalCup ℂ X Y p q (reg σ a) (reg σ b) := by
  induction a using TensorProduct.inductionOn with
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | tmul c x =>
    induction b using TensorProduct.inductionOn with
    | add b b' hb hb' => simp only [map_add, hb, hb']
    | tmul d y => simp only [reg, coefficientNativeExternalCup_tmul, scalarConjugate_tmul, map_mul]

/-- Conjugating the coefficients of a native product word conjugates all
its selected first-cohomology factors. -/
theorem nativeH1ProductClass_conjugate (σ : ℂ ≃ₐ[ℚ] ℂ) :
    ∀ (n : ℕ) (A : Fin (n + 1) → AbelianVariety) (v : ∀ i, ℂ ⊗[ℚ] (A i).variety.rationalCohomology 1),
      scalarConjugate ℚ ℂ _ σ (nativeH1ProductClass ℂ n A v) =
        nativeH1ProductClass ℂ n A (fun i => scalarConjugate ℚ ℂ _ σ (v i))
  | 0, _, _ => rfl
  | n + 1, A, v => by
    let Y := (finiteProduct n fun i => A i.succ).variety
    let F := degreeCast (nativeProduct (A 0).variety Y) (by omega : 1 + (n + 1) = n + 2)
    have h (w : ℂ ⊗[ℚ] (nativeProduct (A 0).variety Y).rationalCohomology (1 + (n + 1))) :
        reg σ (F.baseChange ℂ w) = F.baseChange ℂ (reg σ w) := by
      induction w using TensorProduct.inductionOn with
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul c w => rfl
    change reg σ (F.baseChange ℂ (coefficientNativeExternalCup ℂ (A 0).variety Y 1 (n + 1)
      (v 0) (nativeH1ProductClass ℂ n (fun i => A i.succ) (fun i => v i.succ)))) =
      F.baseChange ℂ (coefficientNativeExternalCup ℂ (A 0).variety Y 1 (n + 1)
        (reg σ (v 0)) (nativeH1ProductClass ℂ n (fun i => A i.succ) (fun i => reg σ (v i.succ))))
    rw [h, nativeExternalCup_conjugate, nativeH1ProductClass_conjugate σ n]

/-- Independent scalar changes in the selected factors multiply in the
actual product cup. -/
theorem nativeH1ProductClass_smul_all {K : Type*} [Field K] [Algebra ℚ K] :
    ∀ (n : ℕ) (A : Fin (n + 1) → AbelianVariety) (v : ∀ i, K ⊗[ℚ] (A i).variety.rationalCohomology 1)
      (c : Fin (n + 1) → K),
      nativeH1ProductClass K n A (fun i => c i • v i) = (∏ i, c i) • nativeH1ProductClass K n A v
  | 0, _, v, c => by simp [nativeH1ProductClass]
  | n + 1, A, v, c => by
    rw [nativeH1ProductClass, nativeH1ProductClass_smul_all n, nativeH1ProductClass]
    simp only [map_smul, LinearMap.smul_apply, smul_smul, Fin.prod_univ_succ, id_eq, mul_comm]

/-- The three inverse-quaternion changes on the binary factors give one
scalar on each actual word. The two elliptic factors have scalar one. -/
theorem native_auxiliary_negative_word (A : Fin 5 → AbelianVariety) (B : Fin 3 → ℂ)
    (vPlus vMinus : Word → ∀ j, ℂ ⊗[ℚ] (A j).variety.rationalCohomology 1)
    (w : Word) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (h : ∀ j, vMinus w j = (Fin.append (fun i : Fin 3 => if w i = 0 then (B i)⁻¹ else 1)
      (fun _ : Fin 2 => (1 : ℂ)) j) • reg σ (vPlus (complement w) j)) :
    nativeH1ProductClass ℂ 4 A (vMinus w) =
      (weight B w)⁻¹ • reg σ (nativeH1ProductClass ℂ 4 A (vPlus (complement w))) := by
  let c := Fin.append (fun i : Fin 3 => if w i = 0 then (B i)⁻¹ else 1) (fun _ : Fin 2 => (1 : ℂ))
  have hw : vMinus w = fun j => c j • reg σ (vPlus (complement w) j) := funext h
  have hc : (∏ j, c j) = (weight B w)⁻¹ := by
    simp only [c, weight, Fin.prod_univ_add (a := 3) (b := 2), Fin.append_left, Fin.append_right,
      Finset.prod_const_one, mul_one, Fin.prod_univ_three, mul_inv_rev]
    split_ifs <;> (try simp only [inv_one]) <;> ring
  rw [hw, nativeH1ProductClass_smul_all, hc, nativeH1ProductClass_conjugate]

#print axioms nativeH1ProductClass_conjugate
#print axioms nativeH1ProductClass_smul_all
#print axioms native_auxiliary_negative_word

end

end Mumford.AbelianProducts

namespace Mumford.QuaternionHodgeStructure

open OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open WeightOne.CM EmbeddingDecomposition.CM EmbeddingHodgeType.CM ScalarDescent.CM
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2100000

private abbrev conj : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
private abbrev reg {W : Type*} [AddCommGroup W] [Module ℚ W] := scalarConjugate ℚ ℂ W conj

private theorem conjugate_baseChange {U V : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
    (e : U ≃ₗ[ℚ] V) (x : ℂ ⊗[ℚ] U) :
    e.baseChange ℚ ℂ _ _ (reg x) = coefficientConjugation V (e.baseChange ℚ ℂ _ _ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x => rfl

variable {E L : Type} [Field E] [NumberField E] [Algebra ℚ E]
  [Field L] [NumberField L] [Algebra ℚ L] [NumberField.IsCMField L]

/-- The two quaternion basis vectors at one field embedding conjugate
to the same ordered coordinate vectors at its conjugate. -/
theorem markedSixfoldEigenvector_conjugate (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) (τ : Emb E) (i : Fin 2) :
    reg (markedSixfoldEigenvector H B τ i) = markedSixfoldEigenvector H B (conjugateEmbedding τ) i := by
  classical
  let e := realizationCoordinateEquiv H B
  apply e.injective
  funext σ
  have hc (v : Complexification (B.abelianVariety.variety.rationalCohomology 1)) :
      e (reg v) σ = conjugateBinary (e v (conjugateEmbedding σ)) := by
    simp only [e, realizationCoordinateEquiv, LinearEquiv.trans_apply, conjugate_baseChange, coordinates_conjugation]
  rw [hc]
  simp only [e, realizationCoordinateEquiv_apply, markedSixfoldEigenvector_coordinates, Pi.single_apply]
  by_cases h : σ = conjugateEmbedding τ
  · fin_cases i <;> simp [h, conjugateBinary]
  · have h' : conjugateEmbedding σ ≠ τ := by
      intro h'
      apply h
      simpa only [conjugateEmbedding_involutive] using congrArg conjugateEmbedding h'
    simp [h, h', conjugateBinary]

omit [NumberField.IsCMField L] in
/-- The coordinate-one vector on the elliptic factor conjugates to the
coordinate-one vector on the opposite embedding. -/
theorem markedEllipticEigenvector_conjugate_zero (ε : TypeHodgeStructure.CMEmbeddingType L)
    (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure) (τ : L →ₐ[ℚ] ℂ) :
    reg (markedEllipticEigenvector ε R τ 0) = markedEllipticEigenvector ε R τ 1 := by
  classical
  let e := (R.comparison.symm.baseChange ℚ ℂ _ _).trans (fieldComplexificationEquiv L)
  apply e.injective
  funext σ
  have hc (v : Complexification (R.abelianVariety.variety.rationalCohomology 1)) :
      e (reg v) σ = star (e v (conjugateEmbedding σ)) := by
    simp only [e, LinearEquiv.trans_apply, conjugate_baseChange,
      TypeHodgeStructure.fieldComplexificationEquiv_conjugation]
  rw [hc]
  change star (Mumford.QuadraticCompanion.ellipticBettiEvaluation ε R (conjugateEmbedding σ)
    (markedEllipticEigenvector ε R τ 0)) =
    Mumford.QuadraticCompanion.ellipticBettiEvaluation ε R σ (markedEllipticEigenvector ε R τ 1)
  rw [markedEllipticEigenvector_coordinates, markedEllipticEigenvector_coordinates]
  simp only [twoEllipticEmbeddings, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_apply]
  by_cases h : σ = conjugateEmbedding τ
  · simp [h]
  · have h' : conjugateEmbedding σ ≠ τ := by
      intro h'
      apply h
      simpa only [conjugateEmbedding_involutive] using congrArg conjugateEmbedding h'
    simp [h, h']

#print axioms markedSixfoldEigenvector_conjugate
#print axioms markedEllipticEigenvector_conjugate_zero

end

end Mumford.QuaternionHodgeStructure
