import MumfordUpstream.CubicVariationSubbundle

/-! Transport Hodge filtrations using the underlying local vector
bundle trivializations of a variation of pure Hodge structure. -/

namespace MumfordUpstream.HodgeFiltrationVariation

open Set Filter Topology TopologicalSpace
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The actual descending Hodge filtration attached to a pure
decomposition. -/
def pureFiltration {V : Type*} [AddCommGroup V] [Module ℚ V] {w : ℕ}
    (H : Pure V w) (k : ℤ) : Submodule ℂ (ℂ ⊗[ℚ] V) :=
  ⨆ p : ℕ, ⨆ q : ℕ, ⨆ (_ : k ≤ (p : ℤ)), H.piece p q

theorem piece_le_pureFiltration
    {V : Type*} [AddCommGroup V] [Module ℚ V] {w : ℕ} (H : Pure V w)
    (p q : ℕ) {k : ℤ} (hk : k ≤ (p : ℤ)) : H.piece p q ≤ pureFiltration H k :=
  le_iSup_of_le p (le_iSup_of_le q (le_iSup_of_le hk le_rfl))

/-- A local vector bundle trivialization with its honest total-space
homeomorphism and its linear maps on individual fibres. -/
structure LocalComplexVectorBundle {S : Type*} [TopologicalSpace S] (W : S → Type*)
    [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)] where
  totalTopology : TopologicalSpace (Sigma W)
  trivializes (s : S) : ∃ (U : Opens S) (_ : s ∈ U) (n : ℕ)
      (e : ∀ u : U, W u.val ≃ₗ[ℂ] (Fin n → ℂ))
      (E : @Homeomorph {z : Sigma W // z.1 ∈ U} (U × (Fin n → ℂ))
        (TopologicalSpace.induced Subtype.val totalTopology) inferInstance),
      ∀ z : {z : Sigma W // z.1 ∈ U}, E z = (⟨z.val.1,z.property⟩,e ⟨z.val.1,z.property⟩ z.val.2)

theorem LocalComplexVectorBundle.eventually_linearEquiv {S : Type*} [TopologicalSpace S]
    {W : S → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
    (B : LocalComplexVectorBundle W) (s : S) :
    ∃ n : ℕ, ∀ᶠ t : S in 𝓝 s, Nonempty (W t ≃ₗ[ℂ] (Fin n → ℂ)) := by
  obtain ⟨U,hs,n,e,_E,_hE⟩ := B.trivializes s
  refine ⟨n,?_⟩
  filter_upwards [U.isOpen.mem_nhds hs] with t ht
  exact ⟨e ⟨t,ht⟩⟩

theorem LocalComplexVectorBundle.finiteDimensional {S : Type*} [TopologicalSpace S]
    {W : S → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
    (B : LocalComplexVectorBundle W) (s : S) : FiniteDimensional ℂ (W s) := by
  obtain ⟨U,hs,n,e,_E,_hE⟩ := B.trivializes s
  exact FiniteDimensional.of_injective (e ⟨s,hs⟩).toLinearMap (e ⟨s,hs⟩).injective

/-- The classical output needed from the smooth projective direct
image, including the subvariation cut out by the negative idempotent. -/
structure PureIHVariationWithSign {S : Type*} [TopologicalSpace S] (V : S → Type*)
    [∀ s, AddCommGroup (V s)] [∀ s, Module ℚ (V s)]
    (w : ℕ) (H : ∀ s, Pure (V s) w) (σ : ∀ s, V s ≃ₗ[ℚ] V s) where
  signPreservesHodge (s : S) (p q : ℕ) : ∀ {x}, x ∈ (H s).piece p q →
    ((σ s).toLinearMap.baseChange ℂ) x ∈ (H s).piece p q
  filtration (k : ℤ) : LocalComplexVectorBundle (fun s => ↥(pureFiltration (H s) k))
  negativeFiltration (k : ℤ) : LocalComplexVectorBundle (fun s =>
    ↥(pureFiltration (H s) k ⊓ ((σ s).toLinearMap.baseChange ℂ + LinearMap.id).ker))

#print axioms LocalComplexVectorBundle.eventually_linearEquiv
#print axioms LocalComplexVectorBundle.finiteDimensional

end
end MumfordUpstream.HodgeFiltrationVariation
