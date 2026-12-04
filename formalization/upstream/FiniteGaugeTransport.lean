import Mumford.ComplexEmbeddingTransitivity
import Mumford.FactorGaugeDescent
import Mumford.QuaternionCoefficientTransport
import MumfordUpstream.ProjectorGalois
import MumfordUpstream.HodgeClosureBaseChange

/-! # Finite-field comparison for the split coefficient action -/

namespace Mumford.ProjectorGalois

open Module
open Mumford.Contractions (embeddingPermutation)
open Mumford.FactorGauge Mumford.HodgeCircle
open Mumford.QuaternionTriple (coordinateCoefficientTransport tensorMatrix)
open OAI.AlgebraicGeometry.ComplexMultiplication.ScalarDescent.CM
open scoped TensorProduct

noncomputable section

variable {K U : Type*} [Field K] [Algebra ℚ K] [AddCommGroup U] [Module ℚ U]

private theorem extendCoefficients_conjugate (k : K →ₐ[ℚ] ℂ)
    (τ : K ≃ₐ[ℚ] K) (σ : ℂ ≃ₐ[ℚ] ℂ) (h : σ.toAlgHom.comp k = k.comp τ.toAlgHom)
    (x : K ⊗[ℚ] U) : extendCoefficients k U (scalarConjugate ℚ K U τ x) =
      scalarConjugate ℚ ℂ U σ (extendCoefficients k U x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    simp only [extendCoefficients_tmul, scalarConjugate_tmul]
    exact congrArg (· ⊗ₜ[ℚ] x) (DFunLike.congr_fun h a).symm
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem coefficient_sum {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
    (d : Basis WeightOneWord L V) (a : WeightOneWord → L) (i : WeightOneWord) :
    d.repr (∑ j, a j • d j) i = a i := by
  classical
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    Basis.repr_self, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem extendCoefficients_repr (k : K →ₐ[ℚ] ℂ)
    (b : Basis WeightOneWord K (K ⊗[ℚ] U)) (d : Basis WeightOneWord ℂ (ℂ ⊗[ℚ] U))
    (hb : ∀ w, extendCoefficients k U (b w) = d w) (x : K ⊗[ℚ] U) (i : WeightOneWord) :
    d.repr (extendCoefficients k U x) i = k (b.repr x i) := by
  have h : extendCoefficients k U x = ∑ j, k (b.repr x j) • d j := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smulₛₗ, hb]
    rfl
  rw [h, coefficient_sum]

/-- If the complex coefficient action factors into three changes of
two-dimensional basis, the actual finite-field coefficient action has
the same factorization over its own field. The label permutation is
identified by the arithmetic embeddings. -/
theorem finiteGauge_of_complex_word_action [Algebra.IsAlgebraic ℚ K]
    {F : Type*} [Field F] [Algebra ℚ F] (k : K →ₐ[ℚ] ℂ)
    (eK : Fin 3 ≃ (F →ₐ[ℚ] K)) (eC : Fin 3 ≃ (F →ₐ[ℚ] ℂ))
    (he : ∀ i, eC i = k.comp (eK i))
    (b : Basis WeightOneWord K (K ⊗[ℚ] U)) (d : Basis WeightOneWord ℂ (ℂ ⊗[ℚ] U))
    (hb : ∀ w, extendCoefficients k U (b w) = d w)
    (hword : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ M : Fin 3 → FactorMatrix ℂ,
      ∀ w, scalarConjugate ℚ ℂ U σ (d w) =
        ∑ v, weightOneGauge M v (w ∘ (embeddingPermutation eC σ).symm) • d v)
    (τ : K ≃ₐ[ℚ] K) : ∃ N : Fin 3 → FactorMatrix K,
      ∀ w, scalarConjugate ℚ K U τ (b w) =
        ∑ v, weightOneGauge N v (w ∘ (embeddingPermutation eK τ).symm) • b v := by
  obtain ⟨σ, hσ⟩ := Mumford.ComplexEmbeddingTransitivity.exists_automorphism_between_embeddings k (k.comp τ.toAlgHom)
  let π := embeddingPermutation eK τ
  have hπ : embeddingPermutation eC σ = π := by
    apply Equiv.ext
    intro i
    apply eC.injective
    have hp (j : Fin 3) : eK (π j) = τ.toAlgHom.comp (eK j) := by
      change eK (eK.symm (τ.toAlgHom.comp (eK j))) = _
      exact eK.apply_symm_apply _
    calc
      eC (embeddingPermutation eC σ i) = σ.toAlgHom.comp (eC i) := by
        change eC (eC.symm (σ.toAlgHom.comp (eC i))) = _
        exact eC.apply_symm_apply _
      _ = (σ.toAlgHom.comp k).comp (eK i) := by rw [he i]; rfl
      _ = k.comp (τ.toAlgHom.comp (eK i)) := by rw [hσ]; rfl
      _ = eC (π i) := by rw [he (π i), hp i]
  obtain ⟨M, hM⟩ := hword σ
  let T : Matrix WeightOneWord WeightOneWord K :=
    fun v w => b.repr (scalarConjugate ℚ K U τ (b (w ∘ π))) v
  have hT : T.map k = weightOneGauge M := by
    ext v w
    change k (b.repr (scalarConjugate ℚ K U τ (b (w ∘ π))) v) = weightOneGauge M v w
    rw [← extendCoefficients_repr k b d hb, extendCoefficients_conjugate k τ σ hσ, hb, hM, hπ]
    have hw : (w ∘ π) ∘ π.symm = w := by funext j; simp
    rw [hw]
    exact coefficient_sum d (fun u => weightOneGauge M u w) v
  have hT0 : T ≠ 0 := by
    intro hz
    let w : WeightOneWord := fun _ => false
    have h : b.repr (scalarConjugate ℚ K U τ (b (w ∘ π))) = 0 := by
      ext v
      exact congrFun₂ hz v w
    apply b.ne_zero (w ∘ π)
    have hi : Function.Injective (scalarConjugate ℚ K U τ) :=
      (TensorProduct.congr τ.toLinearEquiv (LinearEquiv.refl ℚ U)).injective
    apply hi
    rw [map_zero]
    apply b.repr.injective
    rw [map_zero]
    exact h
  obtain ⟨N, hN⟩ := weightOneGauge_descends k T hT0 M hT
  refine ⟨N, ?_⟩
  intro w
  have hw : (w ∘ π.symm) ∘ π = w := by funext j; simp
  calc
    _ = ∑ v, T v (w ∘ π.symm) • b v := by
      simp only [T, hw, b.sum_repr]
    _ = _ := by rw [hN]

#print axioms finiteGauge_of_complex_word_action

private def bitIndex : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i = 1)
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

private def wordIndex : WeightOneWord ≃ Mumford.ExteriorSquare.FactorWord :=
  Equiv.piCongrRight (fun _ => bitIndex)

/-- Reindex the ordinary three-factor standard by the Boolean words used
in the contraction formulas. -/
def booleanWordBasis {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
    (b : Basis Mumford.ExteriorSquare.FactorWord L V) : Basis WeightOneWord L V :=
  b.reindex wordIndex.symm

@[simp] theorem booleanWordBasis_apply {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
    (b : Basis Mumford.ExteriorSquare.FactorWord L V) (w : WeightOneWord) :
    booleanWordBasis b w = b (fun l => if w l then 1 else 0) := by
  rw [booleanWordBasis, Basis.reindex_apply, Equiv.symm_symm]
  rfl

/-- The quaternion coordinate transport gives the Boolean-word action;
its common scalar is absorbed into one of the three factor matrices. -/
theorem booleanWord_action_of_quaternion (d : Basis Mumford.ExteriorSquare.FactorWord ℂ (ℂ ⊗[ℚ] U))
    (σ : ℂ ≃ₐ[ℚ] ℂ) (π : Equiv.Perm (Fin 3))
    (g : Fin 3 → (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (c : ℂ)
    (h : ∀ x, d.equivFun (scalarConjugate ℚ ℂ U σ x) =
      c • coordinateCoefficientTransport σ.toRingEquiv π g (d.equivFun x)) :
    ∃ A : Fin 3 → FactorMatrix ℂ, ∀ w, scalarConjugate ℚ ℂ U σ (booleanWordBasis d w) =
      ∑ v, weightOneGauge A v (w ∘ π.symm) • booleanWordBasis d v := by
  classical
  let A (j : Fin 3) (i k : Bool) : ℂ := (if j = 0 then c else 1) * (g j).val (bitIndex i) (bitIndex k)
  refine ⟨A, ?_⟩
  intro w
  apply (booleanWordBasis d).repr.injective
  ext v
  rw [coefficient_sum]
  simp only [booleanWordBasis, Basis.repr_reindex_apply, Equiv.symm_symm, Basis.reindex_apply]
  change d.equivFun (scalarConjugate ℚ ℂ U σ (d (wordIndex w))) (wordIndex v) = _
  rw [h]
  have hw (y : Mumford.ExteriorSquare.FactorWord) : y ∘ π = wordIndex w ↔ y = wordIndex (w ∘ π.symm) := by
    constructor
    · intro he
      funext j
      simpa [wordIndex, Function.comp_apply] using congrFun he (π.symm j)
    · rintro rfl
      funext j
      simp [wordIndex, Function.comp_apply]
  have hδ : (fun y => σ (d.equivFun (d (wordIndex w)) (y ∘ π))) =
      Pi.single (wordIndex (w ∘ π.symm)) (1 : ℂ) := by
    funext y
    change σ (d.repr (d (wordIndex w)) (y ∘ π)) = _
    rw [Basis.repr_self, Finsupp.single_apply]
    simp [Pi.single_apply, hw, eq_comm]
  change c * (tensorMatrix (fun j => (g j).val)).mulVec
      (fun y => σ (d.equivFun (d (wordIndex w)) (y ∘ π))) (wordIndex v) = _
  rw [hδ, Matrix.mulVec_single_one]
  simp [weightOneGauge, tensorMatrix, A, wordIndex, Fin.prod_univ_three]
  ring

#print axioms booleanWord_action_of_quaternion

/-- The complex quaternion comparison supplies the actual finite action
on a split basis defined over an algebraic coefficient field. -/
theorem finiteGauge_of_quaternion_action [Algebra.IsAlgebraic ℚ K]
    {F : Type*} [Field F] [Algebra ℚ F] (k : K →ₐ[ℚ] ℂ)
    (eK : Fin 3 ≃ (F →ₐ[ℚ] K)) (eC : Fin 3 ≃ (F →ₐ[ℚ] ℂ))
    (he : ∀ i, eC i = k.comp (eK i))
    (b : Basis Mumford.ExteriorSquare.FactorWord K (K ⊗[ℚ] U))
    (d : Basis Mumford.ExteriorSquare.FactorWord ℂ (ℂ ⊗[ℚ] U))
    (hb : ∀ w, extendCoefficients k U (b w) = d w)
    (h : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ (g : Fin 3 → (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (c : ℂ),
      ∀ x, d.equivFun (scalarConjugate ℚ ℂ U σ x) = c •
        coordinateCoefficientTransport σ.toRingEquiv (embeddingPermutation eC σ) g (d.equivFun x))
    (τ : K ≃ₐ[ℚ] K) : ∃ N : Fin 3 → FactorMatrix K,
      ∀ w, scalarConjugate ℚ K U τ (booleanWordBasis b w) =
        ∑ v, weightOneGauge N v (w ∘ (embeddingPermutation eK τ).symm) • booleanWordBasis b v := by
  have hd (w : WeightOneWord) : extendCoefficients k U (booleanWordBasis b w) = booleanWordBasis d w := by
    simp only [booleanWordBasis_apply, hb]
  refine finiteGauge_of_complex_word_action k eK eC he (booleanWordBasis b) (booleanWordBasis d) hd ?_ τ
  intro σ
  obtain ⟨g, c, hg⟩ := h σ
  exact booleanWord_action_of_quaternion d σ (embeddingPermutation eC σ) g c hg

#print axioms finiteGauge_of_quaternion_action

end

end Mumford.ProjectorGalois
