import MumfordUpstream.QuaternionPrimitivePeriodNormalization

/-! The marked line comparison uses the original quaternionic vector
and the primitive Betti class of the compact period. -/

namespace Mumford.QuaternionHodgeStructure

open Module OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM
open Mumford.Cubic Mumford.CyclicPeriodField MumfordUpstream.CyclicPeriodCompactCurve
open scoped Classical

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable (b : CoverType) {E : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
variable [Algebra (PrimitiveDeckField b) E] [IsScalarTower ℚ (PrimitiveDeckField b) E]
variable (m : MarkedPeriod E)

private abbrev H := hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem
private abbrev T := scalarEndomorphism (PrimitiveDeckField b) (primitiveDeckRoot b) (U := E × E)

/-- The marked vector on the original active binary standard. -/
def markedAuxiliaryPeriodVector : Complexification (E × E) :=
  (coordinates E).symm (Pi.single m.active m.vector)

private theorem holomorphicAt_oriented (σ : Emb E) (hσ : m.orient σ = true) :
    m.holomorphicAt σ = if σ = m.active then ℂ ∙ m.vector else ⊥ := by
  classical
  rw [MarkedPeriod.holomorphicAt, ite_eq_left hσ]
  rfl

private theorem root_coordinate_action (v : Complexification (E × E)) (σ : Emb E) :
    coordinates E ((T b).baseChange ℂ v) σ =
      σ (algebraMap (PrimitiveDeckField b) E (primitiveDeckRoot b)) • coordinates E v σ := by
  have h : (T b (E := E)) =
      scalarEndomorphism E (algebraMap (PrimitiveDeckField b) E (primitiveDeckRoot b)) (U := E × E) := by
    apply LinearMap.ext
    intro x
    exact (IsScalarTower.algebraMap_smul E (primitiveDeckRoot b) x).symm
  rw [h, coordinates_scalar]

/-- The holomorphic part in the oriented quadratic character is exactly
the original marked line. The orientation is tested on the deck root. -/
theorem markedAuxiliaryCharacterLine (z : ℂ)
    (hOrient : ∀ σ : Emb E, m.orient σ = true ↔
      σ (algebraMap (PrimitiveDeckField b) E (primitiveDeckRoot b)) = z) :
    (H m).holomorphic ⊓ Mumford.weightOneCharacter (T b) z = ℂ ∙ markedAuxiliaryPeriodVector m := by
  classical
  let v := markedAuxiliaryPeriodVector m
  have hCoord : coordinates E v = Pi.single m.active m.vector := (coordinates E).apply_symm_apply _
  apply le_antisymm
  · intro x hx
    have hxH := (mem_embeddingSubspace E m.holomorphicAt x).mp hx.1
    have hxT := Mumford.mem_weightOneCharacter.mp hx.2
    have hxAct := hxH m.active
    rw [holomorphicAt_oriented m m.active m.active_oriented, ite_eq_left rfl] at hxAct
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hxAct
    have hxOther (σ : Emb E) (hσ : σ ≠ m.active) : coordinates E x σ = 0 := by
      by_cases ho : m.orient σ = true
      · have h := hxH σ
        rwa [holomorphicAt_oriented m σ ho, ite_eq_right hσ, Submodule.mem_bot] at h
      · have hn : σ (algebraMap (PrimitiveDeckField b) E (primitiveDeckRoot b)) ≠ z :=
          fun h => ho ((hOrient σ).mpr h)
        have h := congrArg (fun u => coordinates E u σ) hxT
        rw [root_coordinate_action b x σ, map_smul, Pi.smul_apply] at h
        have hzero : (σ (algebraMap (PrimitiveDeckField b) E (primitiveDeckRoot b)) - z) •
            coordinates E x σ = 0 := by rw [sub_smul, h, sub_self]
        exact (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hn)
    refine Submodule.mem_span_singleton.mpr ⟨a,(coordinates E).injective ?_⟩
    rw [map_smul, hCoord]
    funext σ
    by_cases hσ : σ = m.active
    · subst σ
      simpa only [Pi.smul_apply, Pi.single_eq_same] using ha
    · rw [Pi.smul_apply, Pi.single_eq_of_ne hσ, smul_zero, hxOther σ hσ]
  · apply (Submodule.span_singleton_le_iff_mem v _).mpr
    constructor
    · apply (mem_embeddingSubspace E m.holomorphicAt v).mpr
      intro σ
      rw [hCoord]
      by_cases hσ : σ = m.active
      · subst σ
        rw [Pi.single_eq_same, holomorphicAt_oriented m m.active m.active_oriented, ite_eq_left rfl]
        exact Submodule.mem_span_singleton_self _
      · rw [Pi.single_eq_of_ne hσ]
        exact Submodule.zero_mem _
    · apply Mumford.mem_weightOneCharacter.mpr
      apply (coordinates E).injective
      funext σ
      rw [root_coordinate_action b v σ, map_smul, Pi.smul_apply, hCoord]
      by_cases hσ : σ = m.active
      · subst σ
        rw [(hOrient m.active).mp m.active_oriented]
      · rw [Pi.single_eq_of_ne hσ, smul_zero, smul_zero]

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev P := compactPeriodRationalPrimitiveProjector b p hp ζ hζ
private abbrev J := compactPrimitiveBettiInclusion b p hp ζ hζ

/-- The primitive reference period supplied by the chart has a unique
preimage under the original rational coefficient inclusion and spans the marked line. -/
theorem compactPrimitiveLine_span_of_period (hRoot : IsPrimitiveRoot ζ b.coverDegree)
    (α : compactPeriodBettiH1 b p hp) (hα₀ : α ≠ 0)
    (hαP : α ∈ (compactPeriodVariety b p hp).pureBettiSubspace 1 0)
    (hαE : α ∈ compactPeriodDeckEigenspace b p hp ζ hζ ζ⁻¹)
    (hOne : finrank ℂ (((compactPeriodVariety b p hp).pureBettiSubspace 1 0) ⊓
      compactPeriodDeckEigenspace b p hp ζ hζ ζ⁻¹ : Submodule ℂ (compactPeriodBettiH1 b p hp)) = 1) :
    ∃ x : Complexification (P b p hp ζ hζ).range, J b p hp ζ hζ x = α ∧
      compactPrimitiveMarkedHolomorphicLine b p hp ζ hζ = ℂ ∙ x := by
  let R := ((compactPeriodVariety b p hp).pureBettiSubspace 1 0) ⊓ compactPeriodDeckEigenspace b p hp ζ hζ ζ⁻¹
  let J := J b p hp ζ hζ
  let L := compactPrimitiveMarkedHolomorphicLine b p hp ζ hζ
  have haR : α ∈ J.range := (compactPrimitiveBettiInclusion_range b p hp ζ hζ hRoot).symm ▸ Submodule.mem_sup_right hαE
  obtain ⟨x,hx⟩ := haR
  have hxL : x ∈ L := by
    change J x ∈ R
    rw [hx]
    exact ⟨hαP,hαE⟩
  refine ⟨x,hx,le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem x L).mpr hxL)⟩
  intro y hy
  let a : R := ⟨α,hαP,hαE⟩
  have ha : a ≠ 0 := fun h => hα₀ (congrArg Subtype.val h)
  have hJ : J y ∈ R := hy
  obtain ⟨r,hr⟩ := (finrank_eq_one_iff_of_nonzero' a ha).mp hOne ⟨J y,hJ⟩
  have h := congrArg Subtype.val hr
  change r • α = J y at h
  refine Submodule.mem_span_singleton.mpr ⟨r,(compactPrimitiveBettiInclusion_injective b p hp ζ hζ) ?_⟩
  rw [map_smul,hx]
  exact h

/-- The period comparison may be specified on the one original marked
vector and one actual primitive chart vector. -/
theorem markedAuxiliaryLine_map_of_vector
    (hOrient : ∀ σ : Emb E, m.orient σ = true ↔
      σ (algebraMap (PrimitiveDeckField b) E (primitiveDeckRoot b)) = ζ⁻¹)
    (F : Complexification (E × E) →ₗ[ℂ] Complexification (P b p hp ζ hζ).range)
    (x : Complexification (P b p hp ζ hζ).range)
    (hLine : compactPrimitiveMarkedHolomorphicLine b p hp ζ hζ = ℂ ∙ x)
    (s : ℂ) (hs : s ≠ 0) (hMark : F (markedAuxiliaryPeriodVector m) = s • x) :
    ((H m).holomorphic ⊓ Mumford.weightOneCharacter (T b) ζ⁻¹).map F =
      compactPrimitiveMarkedHolomorphicLine b p hp ζ hζ := by
  rw [markedAuxiliaryCharacterLine b m ζ⁻¹ hOrient, Submodule.map_span,
    Set.image_singleton, hMark, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hs), hLine]

#print axioms markedAuxiliaryCharacterLine
#print axioms compactPrimitiveLine_span_of_period
#print axioms markedAuxiliaryLine_map_of_vector

end

end Mumford.QuaternionHodgeStructure
