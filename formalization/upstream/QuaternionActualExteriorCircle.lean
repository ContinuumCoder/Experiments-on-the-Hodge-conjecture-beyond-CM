import MumfordUpstream.QuaternionExteriorCircle
import MumfordUpstream.QuaternionAbelianAction

/-! The normalized exterior character on the actual auxiliary abelian
sixfold's projected embedding summands. -/

namespace Mumford.QuaternionHodgeStructure

open Module Mumford.HodgeCircle Mumford.BinaryPeriod
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM
open EmbeddingDecomposition.CM EmbeddingHodgeType.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open scoped TensorProduct

noncomputable section

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {E : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]

private abbrev markedHodge (m : MarkedPeriod E) :=
  hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem

private abbrev Realization (m : MarkedPeriod E) := CMKnownResults.CM.HodgeRealization (markedHodge m)

private abbrev H1 {m : MarkedPeriod E} (B : Realization m) := B.abelianVariety.variety.rationalCohomology 1

/-- Transport a coordinatewise marked Hodge type to the actual sixfold's first Betti group. -/
theorem actual_type_of_marked_coordinates (m : MarkedPeriod E) (B : Realization m)
    (H : WeightOneHodgeStructure (H1 B))
    (h₁ : H.holomorphic = B.abelianVariety.h1Holomorphic) (h₂ : H.antiholomorphic = B.abelianVariety.h1Antiholomorphic)
    (ε : Bool) (v : Complexification (H1 B))
    (hv : ∀ σ, realizationCoordinates E (markedHodge m) B v σ ∈
      if ε then m.holomorphicAt σ else m.antiholomorphicAt σ) : v ∈ H.signSubspace ε := by
  let u := B.comparison.symm.toLinearMap.baseChange ℂ v
  have hc : B.comparison.toLinearMap.baseChange ℂ u = v := by
    have h := congrArg (LinearMap.baseChange ℂ) B.comparison.comp_symm
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at h
    exact DFunLike.congr_fun h v
  cases ε
  · change v ∈ H.antiholomorphic
    rw [h₂, ← hc]
    apply (B.antiholomorphic u).mpr
    intro σ _
    exact hv σ
  · change v ∈ H.holomorphic
    rw [h₁, ← hc]
    apply (B.holomorphic u).mpr
    intro σ _
    exact hv σ

/-- Each compact standard is entirely of the Hodge type opposite its orientation. -/
theorem compact_marked_type (m : MarkedPeriod E) (σ : Emb E)
    (ori : Bool) (hori : m.orient σ = ori)
    (hAway : σ ≠ if ori then m.active else conjugateEmbedding m.active) (v : ℂ × ℂ) :
    v ∈ (if !ori then m.holomorphicAt σ else m.antiholomorphicAt σ) := by
  classical
  cases ori
  · have hs : conjugateEmbedding σ ≠ m.active := by
      intro h
      apply hAway
      have hc := congrArg conjugateEmbedding h
      simpa using hc
    simp only [Bool.not_false, MarkedPeriod.holomorphicAt, hori, Bool.false_eq_true, ↓reduceIte]
    change conjugateBinary v ∈
      (if conjugateEmbedding σ = m.active then
        ℂ ∙ orthogonalVector ((conjugateEmbedding σ) m.ξ).im ((conjugateEmbedding σ) m.η).im m.vector else ⊤)
    simp [hs]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, MarkedPeriod.antiholomorphicAt, hori]
    have hs : σ ≠ m.active := by simpa using hAway
    change v ∈ (if σ = m.active then ℂ ∙ orthogonalVector (σ m.ξ).im (σ m.η).im m.vector else ⊤)
    simp [hs]

open Classical in
/-- On the actual marked sixfold, project to three selected embeddings
by the trace-dual projectors of its algebraic field action. In either
orientation the two elliptic characters cancel the two compact slots.
Only the prescribed Hodge type of the active line remains. -/
theorem normalizedExteriorCircle_on_marked_projectors
    (m : MarkedPeriod E) (B : Realization m)
    (H : WeightOneHodgeStructure (H1 B))
    (h₁ : H.holomorphic = B.abelianVariety.h1Holomorphic) (h₂ : H.antiholomorphic = B.abelianVariety.h1Antiholomorphic)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : Basis ι ℚ E) (z : ℂˣ)
    (labels : Fin 3 → Emb E) (ori ε : Bool) (hori : ∀ i, m.orient (labels i) = ori)
    (hCompact : ∀ i, i ≠ (0 : Fin 3) → labels i ≠
      if ori then m.active else conjugateEmbedding m.active)
    (u : Fin 3 → Complexification (H1 B))
    (hLine : realizationCoordinates E (markedHodge m) B (u 0) (labels 0) ∈
      if ε then m.holomorphicAt (labels 0) else m.antiholomorphicAt (labels 0)) :
    let v (j : Fin 3) := ∑ i, labels j (a i) •
      (sixfoldBettiAction E (markedHodge m) B (a.traceDual i)).baseChange ℂ (u j)
    normalizedExteriorCircle H z (!ori) (exteriorPower.ιMulti ℂ 3 v) =
      (↑(z ^ SignSwitch.CM.signValue ε) : ℂ) • (exteriorPower.ιMulti ℂ 3 v) := by
  let v (j : Fin 3) := ∑ i, labels j (a i) •
    (sixfoldBettiAction E (markedHodge m) B (a.traceDual i)).baseChange ℂ (u j)
  let type (j : Fin 3) := if j = 0 then ε else !ori
  have hTyped (j : Fin 3) : v j ∈ H.signSubspace (type j) := by
    apply actual_type_of_marked_coordinates m B H h₁ h₂
    intro σ
    rw [show realizationCoordinates E (markedHodge m) B (v j) σ =
      if labels j = σ then realizationCoordinates E (markedHodge m) B (u j) σ else 0 from
      realizationCoordinates_embedding_projector E (markedHodge m) B a (labels j) σ (u j)]
    by_cases he : labels j = σ
    · subst σ
      by_cases hj : j = 0
      · subst j
        simpa [type] using hLine
      · simpa [type, hj] using compact_marked_type m _ ori (hori j) (hCompact j hj) _
    · cases type j <;> simp [he]
  have hsum : 2 * SignSwitch.CM.signValue (!(!ori)) + ∑ i, SignSwitch.CM.signValue (type i) =
      SignSwitch.CM.signValue ε := by
    cases ori <;> cases ε <;> norm_num [type, Fin.sum_univ_three, SignSwitch.CM.signValue]
  change normalizedExteriorCircle H z (!ori) (exteriorPower.ιMulti ℂ 3 v) = _
  rw [normalizedExteriorCircle, LinearMap.smul_apply, wedge_weight H z 3 type v hTyped, smul_smul,
    ← Units.val_mul, ← zpow_add, hsum]

#print axioms normalizedExteriorCircle_on_marked_projectors

end

end Mumford.QuaternionHodgeStructure
