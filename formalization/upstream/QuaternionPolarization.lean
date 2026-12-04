import MumfordUpstream.QuaternionHodgeStructure
import MumfordUpstream.RiemannRealization
import OAI.AlgebraicGeometry.AbelianVariety.BettiNumbers

/-! # Rational trace polarization of the auxiliary sixfold

The form in §3 is the direct sum of two CM-field trace forms. The
embedding formulas express its Hodge metric as the diagonal Hermitian
form at each label. The hypotheses specify orthogonality and positivity
of the marked Hodge subspaces for these concrete local forms.
-/

namespace Mumford.QuaternionHodgeStructure

noncomputable section

open OAI.AlgebraicGeometry.ComplexMultiplication
open WeightOne.CM EmbeddingDecomposition.CM EmbeddingHodgeType.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open scoped TensorProduct

variable (E : Type) [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]

def traceBinary (ξ η : E) : LinearMap.BilinForm ℚ (E × E) :=
  (TraceForm.cmTracePairing E ξ).compl₁₂ (LinearMap.fst ℚ E E) (LinearMap.fst ℚ E E) +
    (TraceForm.cmTracePairing E η).compl₁₂ (LinearMap.snd ℚ E E) (LinearMap.snd ℚ E E)

@[simp] theorem traceBinary_apply (ξ η : E) (u v : E × E) :
    traceBinary E ξ η u v = TraceForm.cmTracePairing E ξ u.1 v.1 + TraceForm.cmTracePairing E η u.2 v.2 := rfl

private abbrev splitTensor := TensorProduct.prodRight ℚ ℂ ℂ E E

theorem traceBinary_complex (ξ η : E) (u v : Complexification (E × E)) :
    (traceBinary E ξ η).baseChange ℂ u v =
      (TraceForm.cmTracePairing E ξ).baseChange ℂ ((splitTensor E u).1) ((splitTensor E v).1) +
        (TraceForm.cmTracePairing E η).baseChange ℂ ((splitTensor E u).2) ((splitTensor E v).2) := by
  induction u using TensorProduct.inductionOn with
  | tmul a x =>
    induction v using TensorProduct.inductionOn with
    | tmul b y => simp [LinearMap.BilinForm.baseChange_tmul, add_smul]
    | add v w hv hw =>
      simp only [map_add, Prod.fst_add, Prod.snd_add]
      simp only [hv, hw]
      abel
  | add u w hu hw =>
    simp only [map_add, LinearMap.add_apply, Prod.fst_add, Prod.snd_add]
    simp only [hu, hw]
    abel

omit [NumberField E] [NumberField.IsCMField E] in
private theorem traceBinary_conjugate (u : Complexification (E × E)) :
    splitTensor E (coefficientConjugation (E × E) u) =
      (coefficientConjugation E (splitTensor E u).1, coefficientConjugation E (splitTensor E u).2) := by
  induction u using TensorProduct.inductionOn with
  | tmul a v => rfl
  | add u v hu hv => simp [hu, hv]

private theorem imag_coefficient (ξ : E) (hξ : TraceForm.cmFieldConjugation E ξ = -ξ) (σ : Emb E) :
    (σ ξ).re = 0 := by
  have h := congrArg (fun a => (σ a).re) hξ
  simp [TraceForm.cmFieldConjugation_embedding] at h
  linarith

private theorem hodge_self_real_trace (ξ : E) (hξ : TraceForm.cmFieldConjugation E ξ = -ξ)
    (u : Complexification E) :
    (Complex.I * (TraceForm.cmTracePairing E ξ).baseChange ℂ u (coefficientConjugation E u)).im = 0 := by
  rw [Polarization.cmTracePairing_conjugate]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.re_sum]
  exact Finset.sum_eq_zero fun σ _ => by
    rw [Polarization.complex_trace_real_weight, imag_coefficient E ξ hξ σ, zero_mul]

def localMetric (ξ η : E) (σ : Emb E) (v : ℂ × ℂ) : ℝ :=
  (σ ξ).im * Complex.normSq v.1 + (σ η).im * Complex.normSq v.2

theorem traceBinary_hodge_metric (ξ η : E) (u : Complexification (E × E)) :
    (Complex.I * (traceBinary E ξ η).baseChange ℂ u (coefficientConjugation (E × E) u)).re =
      ∑ σ : Emb E, localMetric E ξ η σ (coordinates E u σ) := by
  rw [traceBinary_complex, traceBinary_conjugate, mul_add, Complex.add_re]
  simp only [Polarization.cmTracePairing_hodge_norm, ← Finset.sum_add_distrib]
  rfl

def tracePolarization (P Q : Emb E → Submodule ℂ (ℂ × ℂ))
    (hcompl : ∀ σ, IsCompl (P σ) (Q σ))
    (hconj : ∀ σ v, conjugateBinary v ∈ Q σ ↔ v ∈ P (conjugateEmbedding σ))
    (ξ η : E) (hξ : TraceForm.cmFieldConjugation E ξ = -ξ) (hη : TraceForm.cmFieldConjugation E η = -η)
    (hξ₀ : ξ ≠ 0) (hη₀ : η ≠ 0)
    (hiso : ∀ σ u v, u ∈ P (conjugateEmbedding σ) → v ∈ P σ →
      σ ξ * u.1 * v.1 + σ η * u.2 * v.2 = 0)
    (hpos : ∀ σ v, v ∈ P σ → v ≠ 0 → 0 < localMetric E ξ η σ v) :
    Polarization.WeightOnePolarization (hodgeStructure E P Q hcompl hconj) where
  form := traceBinary E ξ η
  alternating u := by
    simp only [traceBinary_apply, TraceForm.cmTracePairing_isAlt E ξ hξ u.1,
      TraceForm.cmTracePairing_isAlt E η hη u.2, add_zero]
  nondegenerate := by
    have hleft := TraceForm.cmTracePairing_nondegenerate E ξ hξ₀
    have hright := TraceForm.cmTracePairing_nondegenerate E η hη₀
    constructor
    · intro u hu
      exact Prod.ext (hleft.1 _ fun x => by simpa only [traceBinary_apply, map_zero, add_zero] using hu (x, 0))
        (hright.1 _ fun y => by simpa only [traceBinary_apply, map_zero, zero_add] using hu (0, y))
    · intro u hu
      refine Prod.ext (hleft.2 _ fun x => ?_) (hright.2 _ fun y => ?_)
      · simpa only [traceBinary_apply, map_zero, LinearMap.zero_apply, add_zero] using hu (x, 0)
      · simpa only [traceBinary_apply, map_zero, LinearMap.zero_apply, zero_add] using hu (0, y)
  holomorphic_isotropic u hu v hv := by
    rw [traceBinary_complex, TraceForm.cmTracePairing_complex, TraceForm.cmTracePairing_complex,
      ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun σ _ => hiso σ (coordinates E u (conjugateEmbedding σ))
      (coordinates E v σ) ((mem_embeddingSubspace E P u).mp hu _) ((mem_embeddingSubspace E P v).mp hv _)
  hodge_self_real u := by
    rw [traceBinary_complex, traceBinary_conjugate, mul_add, Complex.add_im]
    simp only [hodge_self_real_trace E ξ hξ, hodge_self_real_trace E η hη, add_zero]
  hodge_positive u hu hne := by
    rw [traceBinary_hodge_metric]
    have h (σ : Emb E) : coordinates E u σ ∈ P σ := (mem_embeddingSubspace E P u).mp hu σ
    have hn (σ : Emb E) (hz : coordinates E u σ ≠ 0) := hpos σ (coordinates E u σ) (h σ) hz
    have hweights : ∀ σ ∈ (Finset.univ : Finset (Emb E)), 0 ≤ localMetric E ξ η σ (coordinates E u σ) := by
      intro σ _
      by_cases hz : coordinates E u σ = 0
      · simp [hz, localMetric]
      · exact (hn σ hz).le
    have hnonzero : ∃ σ : Emb E, coordinates E u σ ≠ 0 := by
      by_contra! hz
      apply hne
      apply (coordinates E).injective
      rw [map_zero]
      exact funext hz
    obtain ⟨σ, hσ⟩ := hnonzero
    exact (Finset.sum_pos_iff_of_nonneg hweights).mpr ⟨σ, Finset.mem_univ σ, hn σ hσ⟩

/-- The Riemann criterion gives an abelian sixfold whenever the compositum
has degree six and the binary Hodge data satisfy the trace conditions. -/
theorem realizes_sixfold (hE : Module.finrank ℚ E = 6)
    (P Q : Emb E → Submodule ℂ (ℂ × ℂ))
    (hcompl : ∀ σ, IsCompl (P σ) (Q σ))
    (hconj : ∀ σ v, conjugateBinary v ∈ Q σ ↔ v ∈ P (conjugateEmbedding σ))
    (ξ η : E) (hξ : TraceForm.cmFieldConjugation E ξ = -ξ) (hη : TraceForm.cmFieldConjugation E η = -η)
    (hξ₀ : ξ ≠ 0) (hη₀ : η ≠ 0)
    (hiso : ∀ σ u v, u ∈ P (conjugateEmbedding σ) → v ∈ P σ →
      σ ξ * u.1 * v.1 + σ η * u.2 * v.2 = 0)
    (hpos : ∀ σ v, v ∈ P σ → v ≠ 0 → 0 < localMetric E ξ η σ v) :
    ∃ B : CMKnownResults.CM.HodgeRealization (hodgeStructure E P Q hcompl hconj),
      B.abelianVariety.variety.complexDimension = 6 := by
  obtain ⟨B⟩ := Mumford.polarizedWeightOneH1Realized (hodgeStructure E P Q hcompl hconj)
    (tracePolarization E P Q hcompl hconj ξ η hξ hη hξ₀ hη₀ hiso hpos)
  refine ⟨B, ?_⟩
  have h := B.comparison.finrank_eq
  rw [Module.finrank_prod, hE,
    OAI.AlgebraicGeometry.AbelianVariety.BettiNumbers.Constructions.ExteriorCohomology.abelian_h1_finrank] at h
  omega

end

#print axioms tracePolarization
#print axioms realizes_sixfold

end Mumford.QuaternionHodgeStructure
