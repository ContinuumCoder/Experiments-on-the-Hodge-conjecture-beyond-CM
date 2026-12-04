import MumfordUpstream.QuaternionPeriods
import MumfordUpstream.RationalAbelianActions
import Mumford.SeparabilityTensor

/-! The compositum in Section 3 acts on the auxiliary abelian sixfold up to
isogeny. The action induces its prescribed scalar action on the marked
binary Hodge realization.
-/

namespace Mumford.QuaternionHodgeStructure

open OAI.AlgebraicGeometry.ComplexMultiplication
open WeightOne.CM EmbeddingDecomposition.CM EmbeddingHodgeType.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CM

noncomputable section

variable (E : Type) [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]

def binaryScalarAction : E →ₐ[ℚ] Module.End ℚ (E × E) where
  toFun := scalarEndomorphism E
  map_zero' := by ext x <;> simp [scalarEndomorphism]
  map_one' := by ext x <;> simp [scalarEndomorphism]
  map_add' a b := by ext x <;> simp [scalarEndomorphism, add_smul]
  map_mul' a b := by ext x <;> simp [scalarEndomorphism, mul_smul]
  commutes' q := by
    apply LinearMap.ext
    intro x
    change (algebraMap ℚ E q) • x = q • x
    exact algebraMap_smul E q x

omit [NumberField E] [NumberField.IsCMField E] in
private theorem comparison_inverse (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H)
    (x : Complexification (B.abelianVariety.variety.rationalCohomology 1)) :
    B.comparison.toLinearMap.baseChange ℂ (B.comparison.symm.toLinearMap.baseChange ℂ x) = x := by
  have h := congrArg (LinearMap.baseChange ℂ) B.comparison.comp_symm
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at h
  exact DFunLike.congr_fun h x

def sixfoldBettiAction (H : WeightOneHodgeStructure (E × E)) (B : CMKnownResults.CM.HodgeRealization H) :
    E →ₐ[ℚ] H1End B.abelianVariety :=
  (B.comparison.conjAlgEquiv ℚ).toAlgHom.comp (binaryScalarAction E)

omit [NumberField E] [NumberField.IsCMField E] in
theorem compositum_action_injective (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) (e : E →ₐ[ℚ] RationalGroupEnd B.abelianVariety)
    (he : ∀ a, rationalGroupEndH1 B.abelianVariety (e a) = MulOpposite.op (sixfoldBettiAction E H B a)) :
    Function.Injective e := by
  intro a b hab
  have ha : sixfoldBettiAction E H B a = sixfoldBettiAction E H B b :=
    MulOpposite.op_injective ((he a).symm.trans ((congrArg (rationalGroupEndH1 B.abelianVariety) hab).trans (he b)))
  have hb : binaryScalarAction E a = binaryScalarAction E b := (B.comparison.conjAlgEquiv ℚ).injective ha
  have hfst : a * 1 = b * 1 := congrArg Prod.fst (DFunLike.congr_fun hb ((1, 0) : E × E))
  simpa only [mul_one] using hfst

omit [NumberField.IsCMField E] in
/-- The actual scalar action on the binary Hodge structure extends uniquely
to the rational endomorphisms of each abelian realization of that structure. -/
theorem abelianRealization_compositum_action
    (P Q : Emb E → Submodule ℂ (ℂ × ℂ))
    (hcompl : ∀ σ, IsCompl (P σ) (Q σ))
    (hconj : ∀ σ v, conjugateBinary v ∈ Q σ ↔ v ∈ P (conjugateEmbedding σ))
    (B : CMKnownResults.CM.HodgeRealization (hodgeStructure E P Q hcompl hconj)) :
    ∃! e : E →ₐ[ℚ] RationalGroupEnd B.abelianVariety, ∀ a,
      rationalGroupEndH1 B.abelianVariety (e a) = MulOpposite.op (sixfoldBettiAction E _ B a) := by
  let H := hodgeStructure E P Q hcompl hconj
  let e := B.comparison
  let ρ := sixfoldBettiAction E H B
  have hρ (a : E) (x : Complexification (B.abelianVariety.variety.rationalCohomology 1)) :
      (ρ a).baseChange ℂ x = e.toLinearMap.baseChange ℂ
        ((scalarEndomorphism E a).baseChange ℂ (e.symm.toLinearMap.baseChange ℂ x)) := by
    change (e.conjAlgEquiv ℚ (scalarEndomorphism E a)).baseChange ℂ x = _
    rw [LinearEquiv.conjAlgEquiv_apply]
    simp only [LinearMap.baseChange_comp, LinearMap.comp_apply]
  apply algebraizeRationalFieldAction B.abelianVariety ρ
  · intro a x hx
    rw [hρ]
    apply (B.holomorphic _).mpr
    apply scalar_isHodgeMap E P Q hcompl hconj a
    apply (B.holomorphic _).mp
    change e.toLinearMap.baseChange ℂ (e.symm.toLinearMap.baseChange ℂ x) ∈ _
    rw [comparison_inverse E H B x]
    exact hx
  · intro a x hx
    rw [hρ]
    apply (B.antiholomorphic _).mpr
    apply (scalar_isHodgeMap E P Q hcompl hconj a).map_antiholomorphic
    apply (B.antiholomorphic _).mp
    change e.toLinearMap.baseChange ℂ (e.symm.toLinearMap.baseChange ℂ x) ∈ _
    rw [comparison_inverse E H B x]
    exact hx

/-- The trace-polarized sixfold carries the actual rational compositum action. -/
theorem realizes_sixfold_with_compositum_action (hE : Module.finrank ℚ E = 6)
    (P Q : Emb E → Submodule ℂ (ℂ × ℂ))
    (hcompl : ∀ σ, IsCompl (P σ) (Q σ))
    (hconj : ∀ σ v, conjugateBinary v ∈ Q σ ↔ v ∈ P (conjugateEmbedding σ))
    (ξ η : E) (hξ : TraceForm.cmFieldConjugation E ξ = -ξ) (hη : TraceForm.cmFieldConjugation E η = -η)
    (hξ₀ : ξ ≠ 0) (hη₀ : η ≠ 0)
    (hiso : ∀ σ u v, u ∈ P (conjugateEmbedding σ) → v ∈ P σ →
      σ ξ * u.1 * v.1 + σ η * u.2 * v.2 = 0)
    (hpos : ∀ σ v, v ∈ P σ → v ≠ 0 → 0 < localMetric E ξ η σ v) :
    ∃ B : CMKnownResults.CM.HodgeRealization (hodgeStructure E P Q hcompl hconj),
      B.abelianVariety.variety.complexDimension = 6 ∧
      ∃! e : E →ₐ[ℚ] RationalGroupEnd B.abelianVariety, ∀ a,
        rationalGroupEndH1 B.abelianVariety (e a) = MulOpposite.op (sixfoldBettiAction E _ B a) := by
  obtain ⟨B, hB⟩ := realizes_sixfold E hE P Q hcompl hconj ξ η hξ hη hξ₀ hη₀ hiso hpos
  exact ⟨B, hB, abelianRealization_compositum_action E P Q hcompl hconj B⟩

theorem MarkedPeriod.auxiliarySixfoldWithAction (m : MarkedPeriod E) (hE : Module.finrank ℚ E = 6) :
    ∃ B : CMKnownResults.CM.HodgeRealization (hodgeStructure E m.holomorphicAt m.antiholomorphicAt
      m.complementary m.conjugate_mem), B.abelianVariety.variety.complexDimension = 6 ∧
      ∃! e : E →ₐ[ℚ] RationalGroupEnd B.abelianVariety, ∀ a,
        rationalGroupEndH1 B.abelianVariety (e a) = MulOpposite.op (sixfoldBettiAction E _ B a) := by
  obtain ⟨B, hB⟩ := m.auxiliarySixfold hE
  exact ⟨B, hB, abelianRealization_compositum_action E _ _ m.complementary m.conjugate_mem B⟩

/-- Hermitian conjugation interchanges the two scalar actions in the trace form. -/
theorem traceBinary_scalar_adjoint (ξ η a : E) (x y : E × E) :
    traceBinary E ξ η (scalarEndomorphism E a x) y =
      traceBinary E ξ η x (scalarEndomorphism E (TraceForm.cmFieldConjugation E a) y) := by
  have h (z u v : E) : TraceForm.cmTracePairing E z (a * u) v =
      TraceForm.cmTracePairing E z u (TraceForm.cmFieldConjugation E a * v) := by
    simp only [TraceForm.cmTracePairing_apply, map_mul]
    congr 1
    ring
  exact congrArg₂ (· + ·) (h ξ x.1 y.1) (h η x.2 y.2)

/-- On the actual abelian realization, the pulled-back endomorphisms for
`a` and its conjugate are adjoint for the transported trace polarization. -/
theorem abelianRealization_compositum_adjoint
    (H : WeightOneHodgeStructure (E × E)) (B : CMKnownResults.CM.HodgeRealization H)
    (e : E →ₐ[ℚ] RationalGroupEnd B.abelianVariety)
    (he : ∀ a, rationalGroupEndH1 B.abelianVariety (e a) = MulOpposite.op (sixfoldBettiAction E H B a))
    (ξ η a : E) (x y : B.abelianVariety.variety.rationalCohomology 1) :
    let P := (traceBinary E ξ η).compl₁₂ B.comparison.symm.toLinearMap B.comparison.symm.toLinearMap
    let U := fun b => MulOpposite.unop (rationalGroupEndH1 B.abelianVariety (e b))
    P (U a x) y = P x (U (TraceForm.cmFieldConjugation E a) y) := by
  have h (b : E) (z : B.abelianVariety.variety.rationalCohomology 1) :
      B.comparison.symm (MulOpposite.unop (rationalGroupEndH1 B.abelianVariety (e b)) z) =
        scalarEndomorphism E b (B.comparison.symm z) := by
    rw [he]
    change B.comparison.symm (B.comparison (scalarEndomorphism E b (B.comparison.symm z))) = _
    exact B.comparison.symm_apply_apply _
  dsimp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe]
  rw [h, h]
  exact traceBinary_scalar_adjoint E ξ η a (B.comparison.symm x) (B.comparison.symm y)

omit [NumberField.IsCMField E] in
def realizationCoordinates (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) :
    Complexification (B.abelianVariety.variety.rationalCohomology 1) →ₗ[ℂ] (Emb E → ℂ × ℂ) :=
  (coordinates E).toLinearMap.comp (B.comparison.symm.toLinearMap.baseChange ℂ)

omit [NumberField.IsCMField E] in
theorem realizationCoordinates_scalar (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) (a : E)
    (x : Complexification (B.abelianVariety.variety.rationalCohomology 1)) (τ : Emb E) :
    realizationCoordinates E H B ((sixfoldBettiAction E H B a).baseChange ℂ x) τ =
      τ a • realizationCoordinates E H B x τ := by
  let e := B.comparison
  have h : e.symm.toLinearMap.comp (sixfoldBettiAction E H B a) =
      (scalarEndomorphism E a).comp e.symm.toLinearMap := by
    apply LinearMap.ext
    intro z
    change e.symm (e (scalarEndomorphism E a (e.symm z))) = scalarEndomorphism E a (e.symm z)
    exact e.symm_apply_apply _
  have he := congrArg (LinearMap.baseChange ℂ) h
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at he
  have he' := DFunLike.congr_fun he x
  simp only [LinearMap.comp_apply] at he'
  change coordinates E (e.symm.toLinearMap.baseChange ℂ ((sixfoldBettiAction E H B a).baseChange ℂ x)) τ = _
  rw [he']
  exact coordinates_scalar E a _ τ

omit [NumberField.IsCMField E] in
open Classical in
/-- The trace-dual linear combination of the compositum actions is the
projector onto the specified field embedding on the actual complexified `H¹`. -/
theorem realizationCoordinates_embedding_projector (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℚ E) (σ τ : Emb E)
    (x : Complexification (B.abelianVariety.variety.rationalCohomology 1)) :
    realizationCoordinates E H B (∑ i, σ (b i) •
      (sixfoldBettiAction E H B (b.traceDual i)).baseChange ℂ x) τ =
      if σ = τ then realizationCoordinates E H B x τ else 0 := by
  classical
  have hδ : (∑ i, σ (b i) * τ (b.traceDual i)) = if σ = τ then 1 else 0 := by
    simpa [Mumford.SeparabilityTensor.separabilityTensor] using
      Mumford.SeparabilityTensor.separabilityTensor_evaluate b σ τ
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, realizationCoordinates_scalar,
    smul_smul, ← Finset.sum_smul, hδ]
  split <;> simp

#print axioms realizes_sixfold_with_compositum_action
#print axioms MarkedPeriod.auxiliarySixfoldWithAction
#print axioms compositum_action_injective
#print axioms abelianRealization_compositum_adjoint
#print axioms realizationCoordinates_embedding_projector

end

end Mumford.QuaternionHodgeStructure
