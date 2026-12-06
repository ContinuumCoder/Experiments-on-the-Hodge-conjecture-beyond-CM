import Mumford.QuaternionCorestrictionTensor
import OAI.AlgebraicGeometry.ComplexMultiplication.CM.TraceForm

/-! The norm criterion for the classical quaternion corestriction. -/

namespace Mumford.QuaternionMatrixDescent

open Module OAI.AlgebraicGeometry.ComplexMultiplication.CM

variable {F K E : Type*} [Field F] [NumberField F] [Algebra ℚ F] [NumberField.IsTotallyReal F]
  [Field K] [NumberField K] [Algebra ℚ K] [NumberField.IsCMField K]
  [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Algebra F E] [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ F E]
  [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ]

local notation "γ" => TraceForm.cmFieldConjugation K
local notation "γE" => TraceForm.cmFieldConjugation E

omit [NumberField F] [NumberField.IsTotallyReal F] [Algebra F E] [IsScalarTower ℚ F E] in
theorem cmConjugation_scalar_into_compositum (φ : E →ₐ[K] ℂ) (x : K) :
    TraceForm.cmFieldConjugation E (algebraMap K E x) =
      algebraMap K E (TraceForm.cmFieldConjugation K x) := by
  apply φ.injective
  calc
    _ = star (φ (algebraMap K E x)) := TraceForm.cmFieldConjugation_embedding E (φ.restrictScalars ℚ) _
    _ = algebraMap K ℂ (TraceForm.cmFieldConjugation K x) := by
      rw [φ.commutes]
      exact (TraceForm.cmFieldConjugation_embedding K (IsScalarTower.toAlgHom ℚ K ℂ) x).symm
    _ = _ := (φ.commutes _).symm

/-- For the classical real and CM embeddings, splitting the actual
corestriction tensor is equivalent to the quadratic norm condition. -/
theorem classical_corestriction_isMatrixRing_iff_norm
    {L : Type*} [Field L] [CharZero L] [Algebra ℚ L] [Algebra K L] [IsScalarTower ℚ K L]
    [IsAlgClosed L] [IsGalois K L]
    (hK : finrank ℚ K = 2) (hE : finrank K E = 3)
    (τ : Fin 3 ≃ (E →ₐ[K] L)) (labels : Fin 3 ≃ (F →ₐ[ℚ] L))
    (hLabels : ∀ i x, labels i x = τ i (algebraMap F E x))
    (t : L ≃+* L) (ht : ∀ x : K, algebraMap K L (γ x) = t (algebraMap K L x))
    (hτ : ∀ i x, τ i (γE x) = t (τ i x))
    (a₀ b : F) (r : L) (hr : r ≠ 0) (hb : b ≠ 0) (hrSq : ∀ i, labels i a₀ = r ^ 2)
    (τC : Fin 3 ≃ (E →ₐ[K] ℂ)) (labelsC : Fin 3 ≃ (F →ₐ[ℚ] ℂ))
    (hLabelsC : ∀ i x, labelsC i x = τC i (algebraMap F E x)) :
    Nonempty (corestrictionTensor τ labels a₀ b r hr hb hrSq t ≃+* Matrix (Fin 8) (Fin 8) ℚ) ↔
      ∃ z : K, z ≠ 0 ∧ Algebra.norm ℚ z = Algebra.norm ℚ b := by
  let : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  have hg : γ ≠ 1 := by
    intro e
    apply NumberField.IsCMField.complexConj_ne_one K
    apply AlgEquiv.ext
    intro x
    exact DFunLike.congr_fun e x
  let hs := cmConjugation_scalar_into_compositum (τC 0)
  have hsF (x : F) : γE (algebraMap F E x) = algebraMap F E x := by
    apply (τC 0).injective
    change τC 0 (γE (algebraMap F E x)) = τC 0 (algebraMap F E x)
    rw [show τC 0 (γE (algebraMap F E x)) = star (τC 0 (algebraMap F E x)) from
      TraceForm.cmFieldConjugation_embedding E ((τC 0).restrictScalars ℚ) _, ← hLabelsC]
    exact RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp
      (NumberField.IsTotallyReal.complexEmbedding_isReal (labelsC 0).toRingHom)) x
  exact corestrictionTensor_isMatrixRing_iff_norm τ labels a₀ b r hr hb hrSq t
    hK hE γ hg (TraceForm.cmFieldConjugation_involutive K) γE (TraceForm.cmFieldConjugation_involutive E)
    hs hsF (fun i x => (hLabels i x).symm) ht hτ

#print axioms classical_corestriction_isMatrixRing_iff_norm

end Mumford.QuaternionMatrixDescent
