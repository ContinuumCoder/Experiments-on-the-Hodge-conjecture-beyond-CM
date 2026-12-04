import Mumford.BinaryPeriod
import MumfordUpstream.QuaternionPolarization

/-! # The auxiliary abelian sixfold at a marked quaternionic period

At one embedding of the imaginary quadratic field the two compact
standards are antiholomorphic. The split standard has the positive line
of the marked period and its orthogonal negative line. Conjugating gives
the opposite Hodge decomposition over the other embedding.
-/

namespace Mumford.QuaternionHodgeStructure

noncomputable section

open OAI.AlgebraicGeometry.ComplexMultiplication
open EmbeddingHodgeType.CM OAI.AlgebraicGeometry.ComplexMultiplication.CM
open Mumford.BinaryPeriod
open scoped Classical

private theorem conjugateBinary_twice (x : ℂ × ℂ) : conjugateBinary (conjugateBinary x) = x := by
  ext <;> simp [conjugateBinary]

private theorem conjugateBinary_zero : conjugateBinary 0 = 0 := by
  ext <;> simp [conjugateBinary]

private theorem star_im (z : ℂ) : (star z).im = -z.im := by simp

private def conjugateSubspace (S : Submodule ℂ (ℂ × ℂ)) : Submodule ℂ (ℂ × ℂ) where
  carrier := {x | conjugateBinary x ∈ S}
  zero_mem' := by
    change conjugateBinary 0 ∈ S
    rw [conjugateBinary_zero]
    exact S.zero_mem
  add_mem' := by
    intro x y hx hy
    change conjugateBinary (x + y) ∈ S
    have hadd : conjugateBinary (x + y) = conjugateBinary x + conjugateBinary y := by
      ext <;> simp [conjugateBinary]
    rw [hadd]
    exact S.add_mem hx hy
  smul_mem' c x hx := by
    change conjugateBinary (c • x) ∈ S
    have hsmul : conjugateBinary (c • x) = star c • conjugateBinary x := by
      ext <;> simp [conjugateBinary, smul_eq_mul]
    rw [hsmul]
    exact S.smul_mem (star c) hx

private def conjugateSubspaces : Submodule ℂ (ℂ × ℂ) ≃o Submodule ℂ (ℂ × ℂ) where
  toFun := conjugateSubspace
  invFun := conjugateSubspace
  left_inv S := by
    ext x
    change conjugateBinary (conjugateBinary x) ∈ S ↔ x ∈ S
    rw [conjugateBinary_twice]
  right_inv S := by
    ext x
    change conjugateBinary (conjugateBinary x) ∈ S ↔ x ∈ S
    rw [conjugateBinary_twice]
  map_rel_iff' := by
    intro S T
    constructor
    · intro h x hx
      have hx' : conjugateBinary x ∈ conjugateSubspace S := by
        change conjugateBinary (conjugateBinary x) ∈ S
        simpa only [conjugateBinary_twice] using hx
      have h' : conjugateBinary (conjugateBinary x) ∈ T := h hx'
      simpa only [conjugateBinary_twice] using h'
    · exact fun h _ hx => h hx

variable (E : Type) [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]

/-- The input is the embedding with the varying period and the two trace
coefficients specified in §3. The signs of the coefficients are taken on
one embedding from each conjugate pair. -/
structure MarkedPeriod where
  orient : Emb E → Bool
  orient_conjugate : ∀ σ, orient (conjugateEmbedding σ) = !(orient σ)
  active : Emb E
  active_oriented : orient active = true
  vector : ℂ × ℂ
  ξ : E
  η : E
  imag_ξ : TraceForm.cmFieldConjugation E ξ = -ξ
  imag_η : TraceForm.cmFieldConjugation E η = -η
  opposite_signs : (active ξ).im * (active η).im < 0
  positive_line : 0 < metric (active ξ).im (active η).im vector
  compact_negative : ∀ σ, orient σ = true → σ ≠ active → (σ ξ).im < 0 ∧ (σ η).im < 0

namespace MarkedPeriod

variable {E} (m : MarkedPeriod E)

private def plusHolomorphic (σ : Emb E) : Submodule ℂ (ℂ × ℂ) :=
  if σ = m.active then ℂ ∙ m.vector else ⊥

private def plusAntiholomorphic (σ : Emb E) : Submodule ℂ (ℂ × ℂ) :=
  if σ = m.active then ℂ ∙ orthogonalVector (σ m.ξ).im (σ m.η).im m.vector else ⊤

def holomorphicAt (σ : Emb E) : Submodule ℂ (ℂ × ℂ) :=
  if m.orient σ then m.plusHolomorphic σ else conjugateSubspace (m.plusAntiholomorphic (conjugateEmbedding σ))

def antiholomorphicAt (σ : Emb E) : Submodule ℂ (ℂ × ℂ) :=
  if m.orient σ then m.plusAntiholomorphic σ else conjugateSubspace (m.plusHolomorphic (conjugateEmbedding σ))

private theorem plus_complementary (σ : Emb E) : IsCompl (m.plusHolomorphic σ) (m.plusAntiholomorphic σ) := by
  by_cases ha : σ = m.active
  · subst σ
    simpa [plusHolomorphic, plusAntiholomorphic] using isCompl_orthogonal_line _ _ _ m.positive_line
  · simpa [plusHolomorphic, plusAntiholomorphic, ha] using (isCompl_bot_top : IsCompl (⊥ : Submodule ℂ (ℂ × ℂ)) ⊤)

theorem complementary (σ : Emb E) : IsCompl (m.holomorphicAt σ) (m.antiholomorphicAt σ) := by
  cases h : m.orient σ
  · simp only [holomorphicAt, antiholomorphicAt, h, Bool.false_eq_true, ↓reduceIte]
    change IsCompl (conjugateSubspaces (m.plusAntiholomorphic (conjugateEmbedding σ)))
      (conjugateSubspaces (m.plusHolomorphic (conjugateEmbedding σ)))
    exact conjugateSubspaces.isCompl_iff.mp (m.plus_complementary (conjugateEmbedding σ)).symm
  · simpa [holomorphicAt, antiholomorphicAt, h] using m.plus_complementary σ

theorem conjugate_mem (σ : Emb E) (x : ℂ × ℂ) :
    conjugateBinary x ∈ m.antiholomorphicAt σ ↔ x ∈ m.holomorphicAt (conjugateEmbedding σ) := by
  cases h : m.orient σ
  · simp only [holomorphicAt, antiholomorphicAt, m.orient_conjugate, h, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte]
    change conjugateBinary (conjugateBinary x) ∈ m.plusHolomorphic (conjugateEmbedding σ) ↔ _
    rw [conjugateBinary_twice]
  · simp [holomorphicAt, antiholomorphicAt, m.orient_conjugate, h, conjugateEmbedding_involutive,
      conjugateSubspace]

private theorem plus_positive (σ : Emb E) (x : ℂ × ℂ) (hx : x ∈ m.plusHolomorphic σ) (hn : x ≠ 0) :
    0 < metric (σ m.ξ).im (σ m.η).im x := by
  by_cases ha : σ = m.active
  · subst σ
    exact metric_positive_on_line _ _ _ m.positive_line x (by simpa [plusHolomorphic] using hx) hn
  · exact (hn (by simpa [plusHolomorphic, ha] using hx)).elim

private theorem plus_negative (σ : Emb E) (ho : m.orient σ = true) (x : ℂ × ℂ)
    (hx : x ∈ m.plusAntiholomorphic σ) (hn : x ≠ 0) : metric (σ m.ξ).im (σ m.η).im x < 0 := by
  by_cases ha : σ = m.active
  · subst σ
    exact metric_negative_on_orthogonal_line _ _ m.opposite_signs _ m.positive_line x
      (by simpa [plusAntiholomorphic] using hx) hn
  · exact metric_negative_definite _ _ (m.compact_negative σ ho ha).1 (m.compact_negative σ ho ha).2 x hn

theorem positive (σ : Emb E) (x : ℂ × ℂ) (hx : x ∈ m.holomorphicAt σ) (hn : x ≠ 0) :
    0 < localMetric E m.ξ m.η σ x := by
  cases ho : m.orient σ
  · have hc : conjugateBinary x ∈ m.plusAntiholomorphic (conjugateEmbedding σ) := by
      simpa [holomorphicAt, ho, conjugateSubspace] using hx
    have hc₀ : conjugateBinary x ≠ 0 := by
      intro h
      apply hn
      simpa only [conjugateBinary_twice, conjugateBinary_zero] using congrArg conjugateBinary h
    have hneg := m.plus_negative (conjugateEmbedding σ) (by simp [m.orient_conjugate, ho]) (conjugateBinary x) hc hc₀
    have hmetric : metric ((conjugateEmbedding σ) m.ξ).im ((conjugateEmbedding σ) m.η).im (conjugateBinary x) =
        -localMetric E m.ξ m.η σ x := by
      simpa only [conjugateEmbedding_apply, star_im, conjugateBinary, localMetric, metric] using
        metric_conjugate (σ m.ξ).im (σ m.η).im x
    rw [hmetric] at hneg
    exact neg_neg_iff_pos.mp hneg
  · exact m.plus_positive σ x (by simpa [holomorphicAt, ho] using hx) hn

private theorem plus_orthogonal (σ : Emb E) (x y : ℂ × ℂ)
    (hx : x ∈ m.plusHolomorphic σ) (hy : y ∈ m.plusAntiholomorphic σ) : pairing (σ m.ξ).im (σ m.η).im x y = 0 := by
  by_cases ha : σ = m.active
  · subst σ
    exact pairing_orthogonal_lines _ _ _ _ _ (by simpa [plusHolomorphic] using hx)
      (by simpa [plusAntiholomorphic] using hy)
  · have hx₀ : x = 0 := by simpa [plusHolomorphic, ha] using hx
    simp [hx₀, pairing]

theorem orthogonal (σ : Emb E) (x y : ℂ × ℂ) (hx : x ∈ m.holomorphicAt σ) (hy : y ∈ m.antiholomorphicAt σ) :
    pairing (σ m.ξ).im (σ m.η).im x y = 0 := by
  cases ho : m.orient σ
  · have hx' : conjugateBinary x ∈ m.plusAntiholomorphic (conjugateEmbedding σ) := by
      simpa [holomorphicAt, ho, conjugateSubspace] using hx
    have hy' : conjugateBinary y ∈ m.plusHolomorphic (conjugateEmbedding σ) := by
      simpa [antiholomorphicAt, ho, conjugateSubspace] using hy
    have hz := m.plus_orthogonal (conjugateEmbedding σ) _ _ hy' hx'
    simp only [conjugateEmbedding_apply, star_im, conjugateBinary, pairing_conjugate_swap, neg_eq_zero] at hz
    exact hz
  · exact m.plus_orthogonal σ x y (by simpa [holomorphicAt, ho] using hx)
      (by simpa [antiholomorphicAt, ho] using hy)

private theorem complex_coefficient (a : E) (ha : TraceForm.cmFieldConjugation E a = -a) (σ : Emb E) :
    σ a = Complex.I * (σ a).im := by
  have hr := congrArg (fun z => (σ z).re) ha
  simp [TraceForm.cmFieldConjugation_embedding] at hr
  apply Complex.ext
  · simp [Complex.mul_re]
    linarith
  · simp [Complex.mul_im]

private theorem trace_isotropic (σ : Emb E) (x y : ℂ × ℂ)
    (hx : x ∈ m.holomorphicAt (conjugateEmbedding σ)) (hy : y ∈ m.holomorphicAt σ) :
    σ m.ξ * x.1 * y.1 + σ m.η * x.2 * y.2 = 0 := by
  have ho := m.orthogonal σ y (conjugateBinary x) hy ((m.conjugate_mem σ x).mpr hx)
  have heq : σ m.ξ * x.1 * y.1 + σ m.η * x.2 * y.2 =
      Complex.I * pairing (σ m.ξ).im (σ m.η).im y (conjugateBinary x) := by
    conv_lhs => rw [complex_coefficient m.ξ m.imag_ξ σ, complex_coefficient m.η m.imag_η σ]
    simp [pairing, conjugateBinary]
    ring
  rw [heq, ho, mul_zero]

/-- The polarization of the auxiliary Hodge structure is the original
binary trace form, with both local coefficients retained. -/
def auxiliaryTracePolarization : CM.Polarization.WeightOnePolarization
    (hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem) := by
  have hξ₀ : m.ξ ≠ 0 := by
    intro h
    simpa [h] using m.opposite_signs
  have hη₀ : m.η ≠ 0 := by
    intro h
    simpa [h] using m.opposite_signs
  exact tracePolarization E _ _ m.complementary m.conjugate_mem m.ξ m.η m.imag_ξ m.imag_η hξ₀ hη₀
    m.trace_isotropic m.positive

theorem auxiliaryTracePolarization_form : m.auxiliaryTracePolarization.form = traceBinary E m.ξ m.η := rfl

/-- Every marked positive line with the quaternionic signs has a realized
auxiliary abelian sixfold. The line is allowed to be at any period. -/
theorem auxiliarySixfold (hE : Module.finrank ℚ E = 6) :
    ∃ B : CMKnownResults.CM.HodgeRealization (hodgeStructure E m.holomorphicAt m.antiholomorphicAt
      m.complementary m.conjugate_mem), B.abelianVariety.variety.complexDimension = 6 := by
  obtain ⟨B⟩ := Mumford.polarizedWeightOneH1Realized _ m.auxiliaryTracePolarization
  refine ⟨B, ?_⟩
  have h := B.comparison.finrank_eq
  rw [Module.finrank_prod, hE,
    OAI.AlgebraicGeometry.AbelianVariety.BettiNumbers.Constructions.ExteriorCohomology.abelian_h1_finrank] at h
  omega

end MarkedPeriod

end

#print axioms MarkedPeriod.auxiliarySixfold
#print axioms MarkedPeriod.auxiliaryTracePolarization_form

end Mumford.QuaternionHodgeStructure
