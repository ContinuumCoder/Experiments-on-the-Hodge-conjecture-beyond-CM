import MumfordUpstream.QuaternionWeightOneGalois
import MumfordUpstream.QuaternionFiniteWordBasis
import MumfordUpstream.FiniteGaloisWordBasis
import MumfordUpstream.FiniteGaugeTransport
import OAI.AlgebraicGeometry.ComplexMultiplication.CM.TraceForm

/-! # Intrinsic conjugation in the normalized quaternion period -/

namespace Mumford.QuaternionMatrixDescent

open Module Mumford.QuaternionTensor Mumford.QuaternionTriple Mumford.QuaternionSector
open Mumford.QuadraticSemilinearDescent Mumford.Contractions
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.ScalarDescent.CM
open scoped TensorProduct

noncomputable section

variable {F K E : Type*} [Field F] [NumberField F] [Algebra ℚ F] [NumberField.IsTotallyReal F]
  [Field K] [NumberField K] [Algebra ℚ K] [NumberField.IsCMField K]
  [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Algebra F E] [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ F E]
  [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ]

private abbrev t : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ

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

private theorem conjugation_fixes_totally_real (φ : F →ₐ[ℚ] ℂ) (x : F) : t (φ x) = φ x := by
  have h := NumberField.IsTotallyReal.complexEmbedding_isReal φ.toRingHom
  exact RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp h) x

private theorem conjugation_on_scalar (x : K) :
    t (algebraMap K ℂ x) = algebraMap K ℂ (TraceForm.cmFieldConjugation K x) :=
  (TraceForm.cmFieldConjugation_embedding K (IsScalarTower.toAlgHom ℚ K ℂ) x).symm

omit [Algebra K ℂ] [IsScalarTower ℚ K ℂ] in
private theorem cmConjugation_ne_one_K : TraceForm.cmFieldConjugation K ≠ 1 := by
  intro h
  apply NumberField.IsCMField.complexConj_ne_one K
  apply AlgEquiv.ext
  intro x
  exact DFunLike.congr_fun h x

/-- The norm witness normalizes the actual tensor operator obtained from
intrinsic CM conjugation on the quadratic field and its compositum. -/
def cmNormalizedQuaternionTensor (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (b : F) (z : K) :
    TensorModule K E →ₛₗ[(TraceForm.cmFieldConjugation K).toRingHom] TensorModule K E :=
  z⁻¹ • conjugateTensor (TraceForm.cmFieldConjugation K) (TraceForm.cmFieldConjugation E)
    (cmConjugation_scalar_into_compositum (τ 0)) (algebraMap F E b) (algebraMap ℚ K (Algebra.norm ℚ b))

/-- The normalized tensor is involutive and has the prescribed exact
complex conjugation in the original ordered embeddings. -/
theorem cmNormalizedQuaternionTensor_comparison
    (hK : finrank ℚ K = 2) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hlabel : ∀ i x, labels i x = τ i (algebraMap F E x))
    (b : F) (hb : b ≠ 0) (z : K) (hz : z ≠ 0) (hn : Algebra.norm ℚ z = Algebra.norm ℚ b) :
    Function.Involutive (cmNormalizedQuaternionTensor τ b z) ∧
      ∀ w, quadraticOperator t.toRingEquiv (fun i => τ i (algebraMap F E b)) (sectorCoordinates τ w) =
        algebraMap K ℂ z • sectorCoordinates τ (cmNormalizedQuaternionTensor τ b z w) := by
  let g := TraceForm.cmFieldConjugation K
  let s := TraceForm.cmFieldConjugation E
  have hτ (i : Fin 3) (x : E) : τ i (s x) = t (τ i x) :=
    TraceForm.cmFieldConjugation_embedding E ((τ i).restrictScalars ℚ) x
  have hb' : algebraMap F E b ≠ 0 := (map_ne_zero _).2 hb
  have hsb : s (algebraMap F E b) = algebraMap F E b := by
    apply (τ 0).injective
    change τ 0 (s (algebraMap F E b)) = τ 0 (algebraMap F E b)
    rw [hτ, ← hlabel, conjugation_fixes_totally_real]
  have hnorm : algebraMap K ℂ (algebraMap ℚ K (Algebra.norm ℚ b)) =
      τ 0 (algebraMap F E b) * τ 1 (algebraMap F E b) * τ 2 (algebraMap F E b) := by
    rw [← IsScalarTower.algebraMap_apply, Algebra.norm_eq_prod_embeddings (K := ℚ) (E := ℂ) b]
    simp only [← hlabel]
    exact ((Equiv.prod_comp labels (fun j => j b)).symm).trans (Fin.prod_univ_three _)
  constructor
  · have hz' : z * g z = algebraMap ℚ K (Algebra.norm ℚ b) := by
      letI : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
      rw [← hn, Mumford.CorestrictionNorm.norm_eq_mul_conjugate g cmConjugation_ne_one_K hK, mul_comm]
    apply normalizedInvolution_of_norm g _ (Algebra.norm ℚ b) z hz hz'
    exact conjugateTensor_square g s (cmConjugation_scalar_into_compositum (τ 0))
      (TraceForm.cmFieldConjugation_involutive K) (TraceForm.cmFieldConjugation_involutive E)
      (algebraMap F E b) hb' hsb (Algebra.norm ℚ b)
  · intro w
    exact normalized_quaternion_coordinate_formula g τ s t (cmConjugation_scalar_into_compositum (τ 0))
      conjugation_on_scalar hτ (algebraMap F E b) hb' _ hnorm z hz w

#print axioms cmNormalizedQuaternionTensor_comparison

set_option maxRecDepth 4096 in
/-- The original normalized quaternion comparison supplies the coefficient
action in its marked complex basis. Complex conjugation fixes the real
labels and the tensor normalization comes from the cubic norm. -/
theorem cmNormalizedQuaternionTensor_word_action
    {U : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional K E] [Algebra.IsSeparable K E]
    (hK : finrank ℚ K = 2) (hE : finrank K E = 3) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hlabel : ∀ i x, labels i x = τ i (algebraMap F E x))
    (b : F) (hb : b ≠ 0) (z : K) (hz : z ≠ 0) (hn : Algebra.norm ℚ z = Algebra.norm ℚ b)
    (a : K) (ha : a ≠ 0) (hga : TraceForm.cmFieldConjugation K a = -a)
    (e : U ≃ₗ[ℚ] fixedVectors (TraceForm.cmFieldConjugation K) (cmNormalizedQuaternionTensor τ b z)) :
    let g := TraceForm.cmFieldConjugation K
    let J := cmNormalizedQuaternionTensor τ b z
    let hJ := (cmNormalizedQuaternionTensor_comparison hK τ labels hlabel b hb z hz hn).1
    let d := Basis.ofEquivFun ((e.baseChange ℚ ℂ _ _).trans (rationalWordEquiv g J hJ hK a ha hga τ hE))
    ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ (G : Fin 3 → (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (c : ℂ), c ≠ 0 ∧
      ∀ v, d.equivFun (scalarConjugate ℚ ℂ U σ v) = c •
        coordinateCoefficientTransport σ.toRingEquiv (embeddingPermutation labels σ) G (d.equivFun v) := by
  apply Mumford.HodgeCircle.exists_quaternion_word_coefficient_action
    (TraceForm.cmFieldConjugation K) (cmNormalizedQuaternionTensor τ b z)
    (cmNormalizedQuaternionTensor_comparison hK τ labels hlabel b hb z hz hn).1 hK a ha hga τ hE e
    labels hlabel t cmConjugation_ne_one_K conjugation_on_scalar
    (fun i x => conjugation_fixes_totally_real (labels i) x)
    (fun i => τ i (algebraMap F E b)) (fun i => (map_ne_zero (τ i)).2 ((map_ne_zero _).2 hb))
    (algebraMap K ℂ z) ((map_ne_zero _).2 hz)
  exact (cmNormalizedQuaternionTensor_comparison hK τ labels hlabel b hb z hz hn).2

#print axioms cmNormalizedQuaternionTensor_word_action

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- The marked quaternion representation has one finite Galois field of
definition for its split basis, the three embeddings of the real field,
and the resulting semilinear action. -/
theorem cmNormalizedQuaternionTensor_finite_word_data
    {U : Type} [AddCommGroup U] [Module ℚ U] [FiniteDimensional K E] [Algebra.IsSeparable K E]
    (hK : finrank ℚ K = 2) (hE : finrank K E = 3) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hlabel : ∀ i x, labels i x = τ i (algebraMap F E x))
    (b : F) (hb : b ≠ 0) (z : K) (hz : z ≠ 0) (hn : Algebra.norm ℚ z = Algebra.norm ℚ b)
    (a : K) (ha : a ≠ 0) (hga : TraceForm.cmFieldConjugation K a = -a)
    (e : U ≃ₗ[ℚ] fixedVectors (TraceForm.cmFieldConjugation K) (cmNormalizedQuaternionTensor τ b z))
    (b₀ : Basis Mumford.ExteriorSquare.FactorWord ℚ U) :
    let g := TraceForm.cmFieldConjugation K
    let J := cmNormalizedQuaternionTensor τ b z
    let hJ := (cmNormalizedQuaternionTensor_comparison hK τ labels hlabel b hb z hz hn).1
    let d := Basis.ofEquivFun ((e.baseChange ℚ ℂ _ _).trans (rationalWordEquiv g J hJ hK a ha hga τ hE))
    ∃ (L : FiniteGaloisIntermediateField ℚ (algebraicClosure ℚ ℂ))
      (k : L →ₐ[ℚ] ℂ) (eL : Fin 3 ≃ (F →ₐ[ℚ] L))
      (v : Basis Mumford.ExteriorSquare.FactorWord L (L ⊗[ℚ] U)),
      (∀ i, k.comp (eL i) = labels i) ∧
      (∀ w, Mumford.HodgeCircle.extendCoefficients k U (v w) = d w) ∧
      ∀ σ : L ≃ₐ[ℚ] L, ∃ M : Fin 3 → Mumford.FactorGauge.FactorMatrix L,
        ∀ w, scalarConjugate ℚ L U σ (Mumford.ProjectorGalois.booleanWordBasis v w) =
          ∑ q, Mumford.FactorGauge.weightOneGauge M q (w ∘ (embeddingPermutation eL σ).symm) •
            Mumford.ProjectorGalois.booleanWordBasis v q := by
  dsimp only
  let g := TraceForm.cmFieldConjugation K
  let J := cmNormalizedQuaternionTensor τ b z
  have hJ := (cmNormalizedQuaternionTensor_comparison hK τ labels hlabel b hb z hz hn).1
  let d := Basis.ofEquivFun ((e.baseChange ℚ ℂ _ _).trans (rationalWordEquiv g J hJ hK a ha hga τ hE))
  obtain ⟨L₀, hL₀, v₀, hv₀⟩ := Mumford.HodgeCircle.exists_finite_quaternion_word_basis
    g J hJ hK a ha hga τ hE e b₀
  let : FiniteDimensional ℚ L₀ := hL₀
  obtain ⟨L, k, eL, v, hl, hv⟩ := Mumford.HodgeCircle.exists_finite_galois_basis_with_cubic_labels L₀ v₀ labels
  have hcomp (w : Mumford.ExteriorSquare.FactorWord) :
      Mumford.HodgeCircle.extendCoefficients k U (v w) = d w := (hv w).trans (hv₀ w)
  refine ⟨L, k, eL, v, hl, hcomp, ?_⟩
  intro σ
  refine Mumford.ProjectorGalois.finiteGauge_of_quaternion_action k eL labels (fun j => (hl j).symm) v d hcomp ?_ σ
  intro ρ
  obtain ⟨G, c, _, hd⟩ := cmNormalizedQuaternionTensor_word_action hK hE τ labels hlabel b hb z hz hn a ha hga e ρ
  exact ⟨G, c, hd⟩

#print axioms cmNormalizedQuaternionTensor_finite_word_data

end

end Mumford.QuaternionMatrixDescent
