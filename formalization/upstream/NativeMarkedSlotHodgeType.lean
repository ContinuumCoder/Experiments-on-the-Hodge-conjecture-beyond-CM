import MumfordUpstream.NativeSlotHodgeType
import MumfordUpstream.NativeMarkedAuxiliaryWords
import MumfordUpstream.QuaternionActualExteriorCircle
import OAI.AlgebraicGeometry.ComplexMultiplication.Hodge.Transport

/-! # The Hodge types of the actual marked auxiliary cube words -/

namespace Mumford.QuaternionHodgeStructure

open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open WeightOne.CM EmbeddingDecomposition.CM EmbeddingHodgeType.CM CohomologyBaseChange.CM
open Mumford.AbelianProducts
open Mumford.ExteriorSquare (CupComparison HodgeOne)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

variable {E L : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Field L] [NumberField L] [Algebra ℚ L]

private abbrev markedHodge (m : MarkedPeriod E) :=
  hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem

private abbrev Sixfold (m : MarkedPeriod E) := CMKnownResults.CM.HodgeRealization (markedHodge m)

open Classical in
/-- Realize a binary vector on a single marked embedding in the actual
first Betti group of the auxiliary sixfold. -/
def markedSixfoldVector (m : MarkedPeriod E) (B : Sixfold m) (σ : Emb E) (x : ℂ × ℂ) :
    Complexification (B.abelianVariety.variety.rationalCohomology 1) :=
  (realizationCoordinateEquiv (markedHodge m) B).symm (Pi.single σ x)

open Classical in
theorem markedSixfoldVector_mem_type (m : MarkedPeriod E) (B : Sixfold m)
    (σ : Emb E) (x : ℂ × ℂ) (s : Bool)
    (hx : x ∈ if s then m.holomorphicAt σ else m.antiholomorphicAt σ) :
    markedSixfoldVector m B σ x ∈ if s then B.abelianVariety.h1Holomorphic else B.abelianVariety.h1Antiholomorphic := by
  let J := (markedHodge m).transport B.comparison
  have h₁ : J.holomorphic = B.abelianVariety.h1Holomorphic := by
    ext v
    obtain ⟨u, rfl⟩ := (B.comparison.baseChange ℚ ℂ _ _).surjective v
    exact ((markedHodge m).transport_holomorphic B.comparison u).trans (B.holomorphic u).symm
  have h₂ : J.antiholomorphic = B.abelianVariety.h1Antiholomorphic := by
    ext v
    obtain ⟨u, rfl⟩ := (B.comparison.baseChange ℚ ℂ _ _).surjective v
    exact ((markedHodge m).transport_antiholomorphic B.comparison u).trans (B.antiholomorphic u).symm
  have h := actual_type_of_marked_coordinates m B J h₁ h₂ s (markedSixfoldVector m B σ x) (by
      intro τ
      change realizationCoordinates E (markedHodge m) B (markedSixfoldVector m B σ x) τ ∈ _
      rw [← realizationCoordinateEquiv_apply, markedSixfoldVector, LinearEquiv.apply_symm_apply]
      by_cases he : τ = σ
      · subst τ
        simpa only [Pi.single_eq_same] using hx
      · rw [Pi.single_eq_of_ne he]
        exact Submodule.zero_mem _)
  cases s
  · exact h₂ ▸ h
  · exact h₁ ▸ h

private theorem markedEllipticEigenvector_mem_type (δ : TypeHodgeStructure.CMEmbeddingType L)
    (R : CMKnownResults.CM.HodgeRealization δ.hodgeStructure) (τ : L →ₐ[ℚ] ℂ) (i : Fin 2) :
    markedEllipticEigenvector δ R τ i ∈ if δ.val (twoEllipticEmbeddings τ i)
      then R.abelianVariety.h1Holomorphic else R.abelianVariety.h1Antiholomorphic := by
  cases h : δ.val (twoEllipticEmbeddings τ i)
  · exact (R.antiholomorphic _).mpr ((δ.embeddingVector_mem_subspace false _).mpr h)
  · exact (R.holomorphic _).mpr ((δ.embeddingVector_mem_subspace true _).mpr h)

private theorem orientedEllipticEigenvector_mem_type (δ : TypeHodgeStructure.CMEmbeddingType L)
    (R : CMKnownResults.CM.HodgeRealization δ.hodgeStructure) (τ : L →ₐ[ℚ] ℂ) (hτ : δ.val τ = true)
    (o : Bool) :
    markedEllipticEigenvector δ R τ (if o then 0 else 1) ∈
      if o then R.abelianVariety.h1Holomorphic else R.abelianVariety.h1Antiholomorphic := by
  cases o
  · simpa [twoEllipticEmbeddings, δ.property τ, hτ] using markedEllipticEigenvector_mem_type δ R τ 1
  · simpa [twoEllipticEmbeddings, hτ] using markedEllipticEigenvector_mem_type δ R τ 0

/-- The geometric word uses three chosen sixfold embeddings and the
elliptic eigenline of the common label orientation twice. -/
def orientedMarkedAuxiliarySlots (m : MarkedPeriod E) (B : Sixfold m) (labels : Fin 3 → Emb E)
    (δ : TypeHodgeStructure.CMEmbeddingType L) (R : CMKnownResults.CM.HodgeRealization δ.hodgeStructure)
    (τ : L →ₐ[ℚ] ℂ) (o : Bool) (x : Fin 3 → ℂ × ℂ) (j : Fin 5) :
    Complexification ((auxiliaryFactor B.abelianVariety R.abelianVariety j).variety.rationalCohomology 1) := by
  refine Fin.cases ?_ (fun j => ?_) j
  · exact markedSixfoldVector m B (labels 0) (x 0)
  refine Fin.cases ?_ (fun j => ?_) j
  · exact markedSixfoldVector m B (labels 1) (x 1)
  refine Fin.cases ?_ (fun j => ?_) j
  · exact markedSixfoldVector m B (labels 2) (x 2)
  refine Fin.cases ?_ (fun j => ?_) j
  · exact markedEllipticEigenvector δ R τ (if o then 0 else 1)
  exact Fin.cases (markedEllipticEigenvector δ R τ (if o then 0 else 1)) (fun j => j.elim0) j

private def auxiliaryTypes (active : Fin 3) (o s : Bool) : Fin 5 → Bool :=
  ![if (0 : Fin 3) = active then s else !o, if (1 : Fin 3) = active then s else !o,
    if (2 : Fin 3) = active then s else !o, o, o]

private theorem orientedMarkedAuxiliarySlots_mem_types (m : MarkedPeriod E) (B : Sixfold m)
    (labels : Fin 3 → Emb E) (δ : TypeHodgeStructure.CMEmbeddingType L)
    (R : CMKnownResults.CM.HodgeRealization δ.hodgeStructure) (τ : L →ₐ[ℚ] ℂ) (hτ : δ.val τ = true)
    (active : Fin 3) (o s : Bool) (x : Fin 3 → ℂ × ℂ) (ho : ∀ i, m.orient (labels i) = o)
    (hc : ∀ i, i ≠ active → labels i ≠ if o then m.active else conjugateEmbedding m.active)
    (hs : x active ∈ if s then m.holomorphicAt (labels active) else m.antiholomorphicAt (labels active)) (j : Fin 5) :
    orientedMarkedAuxiliarySlots m B labels δ R τ o x j ∈
      if auxiliaryTypes active o s j then (auxiliaryFactor B.abelianVariety R.abelianVariety j).h1Holomorphic
      else (auxiliaryFactor B.abelianVariety R.abelianVariety j).h1Antiholomorphic := by
  have h (i : Fin 3) : x i ∈ if (if i = active then s else !o) then
      m.holomorphicAt (labels i) else m.antiholomorphicAt (labels i) := by
    by_cases hi : i = active
    · subst i
      simpa using hs
    · simpa [hi] using compact_marked_type m (labels i) o (ho i) (hc i hi) (x i)
  fin_cases j
  · exact markedSixfoldVector_mem_type m B (labels 0) (x 0) _ (h 0)
  · exact markedSixfoldVector_mem_type m B (labels 1) (x 1) _ (h 1)
  · exact markedSixfoldVector_mem_type m B (labels 2) (x 2) _ (h 2)
  · exact orientedEllipticEigenvector_mem_type δ R τ hτ o
  · exact orientedEllipticEigenvector_mem_type δ R τ hτ o

/-- In the actual fifth Betti group of the auxiliary product, the two
elliptic types cancel the two compact types. The active line therefore
determines bidegree (3,2) or (2,3), as required before the Tate twist (2). -/
theorem orientedMarkedAuxiliaryWord_mem_pure_at (m : MarkedPeriod E) (B : Sixfold m)
    (labels : Fin 3 → Emb E) (δ : TypeHodgeStructure.CMEmbeddingType L)
    (R : CMKnownResults.CM.HodgeRealization δ.hodgeStructure) (τ : L →ₐ[ℚ] ℂ) (hτ : δ.val τ = true)
    {J : HodgeOne (auxiliaryProduct B.abelianVariety R.abelianVariety)}
    (C : CupComparison (auxiliaryProduct B.abelianVariety R.abelianVariety) J)
    (h₁ : J.holomorphic = (auxiliaryProduct B.abelianVariety R.abelianVariety).h1Holomorphic)
    (h₂ : J.antiholomorphic = (auxiliaryProduct B.abelianVariety R.abelianVariety).h1Antiholomorphic)
    (active : Fin 3) (o s : Bool) (x : Fin 3 → ℂ × ℂ) (ho : ∀ i, m.orient (labels i) = o)
    (hc : ∀ i, i ≠ active → labels i ≠ if o then m.active else conjugateEmbedding m.active)
    (hs : x active ∈ if s then m.holomorphicAt (labels active) else m.antiholomorphicAt (labels active)) :
    let A := auxiliaryProduct B.abelianVariety R.abelianVariety
    let y := singularCohomologyComplexification (Betti.Scheme.schemePointSpace A.toOver) 5
      (nativeH1ProductClass ℂ 4 (auxiliaryFactor B.abelianVariety R.abelianVariety)
        (orientedMarkedAuxiliarySlots m B labels δ R τ o x))
    if s then y ∈ A.variety.pureBettiSubspace 3 2 else y ∈ A.variety.pureBettiSubspace 2 3 := by
  have ht := orientedMarkedAuxiliarySlots_mem_types m B labels δ R τ hτ active o s x ho hc hs
  cases s
  · exact nativeAuxiliaryWord_mem_23 B.abelianVariety R.abelianVariety C h₁ h₂
      (auxiliaryTypes active o false) (by cases o <;> fin_cases active <;> decide)
      (by cases o <;> fin_cases active <;> decide) _ ht
  · exact nativeAuxiliaryWord_mem_32 B.abelianVariety R.abelianVariety C h₁ h₂
      (auxiliaryTypes active o true) (by cases o <;> fin_cases active <;> decide)
      (by cases o <;> fin_cases active <;> decide) _ ht

theorem orientedMarkedAuxiliaryWord_mem_pure (m : MarkedPeriod E) (B : Sixfold m)
    (labels : Fin 3 → Emb E) (δ : TypeHodgeStructure.CMEmbeddingType L)
    (R : CMKnownResults.CM.HodgeRealization δ.hodgeStructure) (τ : L →ₐ[ℚ] ℂ) (hτ : δ.val τ = true)
    {J : HodgeOne (auxiliaryProduct B.abelianVariety R.abelianVariety)}
    (C : CupComparison (auxiliaryProduct B.abelianVariety R.abelianVariety) J)
    (h₁ : J.holomorphic = (auxiliaryProduct B.abelianVariety R.abelianVariety).h1Holomorphic)
    (h₂ : J.antiholomorphic = (auxiliaryProduct B.abelianVariety R.abelianVariety).h1Antiholomorphic)
    (o s : Bool) (x : Fin 3 → ℂ × ℂ) (ho : ∀ i, m.orient (labels i) = o)
    (hc : ∀ i, i ≠ (0 : Fin 3) → labels i ≠ if o then m.active else conjugateEmbedding m.active)
    (hs : x 0 ∈ if s then m.holomorphicAt (labels 0) else m.antiholomorphicAt (labels 0)) :
    let A := auxiliaryProduct B.abelianVariety R.abelianVariety
    let y := singularCohomologyComplexification (Betti.Scheme.schemePointSpace A.toOver) 5
      (nativeH1ProductClass ℂ 4 (auxiliaryFactor B.abelianVariety R.abelianVariety)
        (orientedMarkedAuxiliarySlots m B labels δ R τ o x))
    if s then y ∈ A.variety.pureBettiSubspace 3 2 else y ∈ A.variety.pureBettiSubspace 2 3 :=
  orientedMarkedAuxiliaryWord_mem_pure_at m B labels δ R τ hτ C h₁ h₂ 0 o s x ho hc hs

#print axioms markedSixfoldVector_mem_type
#print axioms orientedMarkedAuxiliaryWord_mem_pure_at
#print axioms orientedMarkedAuxiliaryWord_mem_pure

end

end Mumford.QuaternionHodgeStructure
