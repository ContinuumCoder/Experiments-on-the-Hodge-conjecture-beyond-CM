import Mumford.QuaternionNormComparison
import Mumford.QuaternionSplitTensorActions

/-! # Corestriction in the actual tensor of the conjugate quaternion algebras -/

namespace Mumford.QuaternionMatrixDescent

open Module QuaternionTriple QuaternionTensor QuaternionSector QuadraticSemilinearDescent
open scoped Quaternion TensorProduct

noncomputable section

set_option maxRecDepth 4096

variable {k F K E L : Type*} [Field k] [CharZero k] [Field F] [Field K] [Field E] [Field L]
  [Algebra k F] [Algebra k K] [Algebra k L] [Algebra K E] [Algebra K L] [Algebra F E]
  [CharZero L]

variable (τ : Fin 3 ≃ (E →ₐ[K] L)) (σ : Fin 3 ≃ (F →ₐ[k] L))
  (a b : F) (r : L) (hr : r ≠ 0) (hb : b ≠ 0) (ha : ∀ i, σ i a = r ^ 2)
  (t : L ≃+* L)

/-- The conjugate quaternion tensor acts on the product of the three
standard modules. This is the tensor of the three split actions. -/
def conjugateTensorStandardAction :
    conjugateTensorProduct σ a b ≃ₐ[L] End L (SplitModule L) :=
  (conjugateTensorEquiv σ a b r hr hb ha).trans Matrix.toLinAlgEquiv'

/-- The descended subring is taken inside the tensor of the three actual
scalar extensions of the quaternion algebra. -/
def corestrictionTensor : Subring (conjugateTensorProduct σ a b) :=
  (operators τ t (fun i => τ i (algebraMap F E b))).comap
    (conjugateTensorStandardAction σ a b r hr hb ha).toRingHom

/-- The split representation identifies the actual tensor subring with
the corresponding operators on the word representation. -/
def corestrictionTensorOperators :
    corestrictionTensor τ σ a b r hr hb ha t ≃+*
      operators τ t (fun i => τ i (algebraMap F E b)) :=
  (conjugateTensorStandardAction σ a b r hr hb ha).toRingEquiv.restrict _ _ (fun _ => Iff.rfl)

variable [FiniteDimensional K E] [Algebra.IsSeparable K E] [IsAlgClosed L] [IsGalois K L]

omit [CharZero k] [Algebra k K] in
/-- An element in the original quaternion tensor descends exactly when
it is fixed under the cubic relabelling and the quadratic conjugation in
the split representation. Both operations are given on elementary
tensors by the arithmetic coefficient formulas. -/
theorem mem_corestrictionTensor_iff (hE : finrank K E = 3)
    (x : conjugateTensorProduct σ a b) :
    x ∈ corestrictionTensor τ σ a b r hr hb ha t ↔
      let M := conjugateTensorEquiv σ a b r hr hb ha x
      let B (i : Fin 3) := τ i (algebraMap F E b)
      (∀ ρ : L ≃ₐ[K] L, ∀ v, sectorGaloisAction τ ρ (M.mulVec v) =
        M.mulVec (sectorGaloisAction τ ρ v)) ∧
      (∀ v, quadraticOperator t B (M.mulVec v) = M.mulVec (quadraticOperator t B v)) :=
  mem_operators_iff_galois τ t (fun i => τ i (algebraMap F E b)) hE
    (conjugateTensorStandardAction σ a b r hr hb ha x)

variable [Algebra k E] [IsScalarTower k K E] [IsScalarTower k K L]
  [FiniteDimensional k F] [Algebra.IsSeparable k F] [FiniteDimensional k K] [IsGalois k K]

/-- The splitting condition on the descended tensor of actual quaternion
algebras is equivalent to the norm condition on the original parameter. -/
theorem corestrictionTensor_isMatrixRing_iff_norm
    (hK : finrank k K = 2) (hE : finrank K E = 3)
    (g : K ≃ₐ[k] K) (hg : g ≠ 1) (hg₂ : Function.Involutive g)
    (s : E ≃ₐ[k] E) (hs₂ : Function.Involutive s)
    (hs : ∀ y : K, s (algebraMap K E y) = algebraMap K E (g y))
    (hsF : ∀ y : F, s (algebraMap F E y) = algebraMap F E y)
    (hσ : ∀ i y, τ i (algebraMap F E y) = σ i y)
    (ht : ∀ y : K, algebraMap K L (g y) = t (algebraMap K L y))
    (hτ : ∀ i y, τ i (s y) = t (τ i y)) :
    Nonempty (corestrictionTensor τ σ a b r hr hb ha t ≃+* Matrix (Fin 8) (Fin 8) k) ↔
       ∃ z : K, z ≠ 0 ∧ Algebra.norm k z = Algebra.norm k b := by
  let e := corestrictionTensorOperators τ σ a b r hr hb ha t
  have h := descendedOperators_isMatrixRing_iff_norm hK hE g hg hg₂ s hs₂ hs hsF τ σ hσ t ht hτ b hb
  constructor
  · rintro ⟨M⟩
    exact h.mp ⟨e.symm.trans M⟩
  · intro hn
    obtain ⟨M⟩ := h.mpr hn
    exact ⟨e.trans M⟩

#print axioms mem_corestrictionTensor_iff
#print axioms corestrictionTensor_isMatrixRing_iff_norm

end

end Mumford.QuaternionMatrixDescent
