import OAI.AlgebraicGeometry.ComplexMultiplication.CM.Polarization
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! # Hodge decomposition on the binary module over the compositum

The complexification of the rational module in §3 has one binary factor
at each actual field embedding. The Hodge subspaces can have different
dimensions at different embeddings. Conjugate embeddings have opposite
Hodge types.
-/

namespace Mumford.QuaternionHodgeStructure

noncomputable section

open OAI.AlgebraicGeometry.ComplexMultiplication
open WeightOne.CM EmbeddingDecomposition.CM EmbeddingHodgeType.CM
open scoped TensorProduct

variable (E : Type*) [Field E] [NumberField E] [Algebra ℚ E]

abbrev Emb := E →ₐ[ℚ] ℂ

def splitBinary : Complexification (E × E) ≃ₗ[ℂ] ((Emb E → ℂ) × (Emb E → ℂ)) :=
  (TensorProduct.prodRight ℚ ℂ ℂ E E).trans
    ((fieldComplexificationEquiv E).prodCongr (fieldComplexificationEquiv E))

def coordinates : Complexification (E × E) ≃ₗ[ℂ] (Emb E → ℂ × ℂ) :=
  (splitBinary E).trans {
    toFun := fun v σ => (v.1 σ, v.2 σ)
    invFun := fun v => (fun σ => (v σ).1, fun σ => (v σ).2)
    left_inv := by intro v; rfl
    right_inv := by intro v; rfl
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

@[simp] theorem coordinates_tmul (a : ℂ) (v : E × E) (σ : Emb E) :
    coordinates E (a ⊗ₜ[ℚ] v) σ = (a * σ v.1, a * σ v.2) := by
  change ((fieldComplexificationEquiv E) (a ⊗ₜ[ℚ] v.1) σ,
    (fieldComplexificationEquiv E) (a ⊗ₜ[ℚ] v.2) σ) = _
  simp

def conjugateBinary (v : ℂ × ℂ) : ℂ × ℂ := (star v.1, star v.2)

theorem coordinates_conjugation (u : Complexification (E × E)) (σ : Emb E) :
    coordinates E (coefficientConjugation (E × E) u) σ =
      conjugateBinary (coordinates E u (conjugateEmbedding σ)) := by
  induction u using TensorProduct.inductionOn with
  | tmul a v => simp [conjugateBinary, conjugateEmbedding_apply, mul_comm]
  | add u v hu hv =>
    simp only [map_add, Pi.add_apply, hu, hv]
    ext <;> simp [conjugateBinary]

def embeddingSubspace (P : Emb E → Submodule ℂ (ℂ × ℂ)) : Submodule ℂ (Complexification (E × E)) :=
  (Submodule.pi Set.univ P).comap (coordinates E).toLinearMap

theorem mem_embeddingSubspace (P : Emb E → Submodule ℂ (ℂ × ℂ)) (u : Complexification (E × E)) :
    u ∈ embeddingSubspace E P ↔ ∀ σ, coordinates E u σ ∈ P σ := by
  simp [embeddingSubspace, Submodule.mem_pi]

def hodgeStructure (P Q : Emb E → Submodule ℂ (ℂ × ℂ))
    (hcompl : ∀ σ, IsCompl (P σ) (Q σ))
    (hconj : ∀ σ v, conjugateBinary v ∈ Q σ ↔ v ∈ P (conjugateEmbedding σ)) :
    WeightOneHodgeStructure (E × E) where
  holomorphic := embeddingSubspace E P
  antiholomorphic := embeddingSubspace E Q
  complementary := by
    refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩
    · intro u hu hv
      apply (coordinates E).injective
      funext σ
      have hu' := (mem_embeddingSubspace E P u).mp hu σ
      have hv' := (mem_embeddingSubspace E Q u).mp hv σ
      simpa using Submodule.disjoint_def.mp (hcompl σ).disjoint (coordinates E u σ) hu' hv'
    · apply top_unique
      intro u _
      have f (σ : Emb E) : ∃ p ∈ P σ, ∃ q ∈ Q σ, p + q = coordinates E u σ :=
        Submodule.mem_sup.mp (by rw [(hcompl σ).sup_eq_top]; exact Submodule.mem_top)
      choose p hp q hq he using f
      refine Submodule.mem_sup.mpr ⟨(coordinates E).symm p, ?_, (coordinates E).symm q, ?_, ?_⟩
      · exact (mem_embeddingSubspace E P _).mpr (by simpa only [LinearEquiv.apply_symm_apply] using hp)
      · exact (mem_embeddingSubspace E Q _).mpr (by simpa only [LinearEquiv.apply_symm_apply] using hq)
      · apply (coordinates E).injective
        simp only [map_add, LinearEquiv.apply_symm_apply]
        exact funext he
  conjugate_mem u := by
    rw [mem_embeddingSubspace, mem_embeddingSubspace]
    simp only [coordinates_conjugation, hconj]
    constructor
    · intro h σ
      simpa only [conjugateEmbedding_involutive] using h (conjugateEmbedding σ)
    · exact fun h σ => h (conjugateEmbedding σ)

theorem coordinates_scalar (b : E) (u : Complexification (E × E)) (σ : Emb E) :
    coordinates E ((scalarEndomorphism E b).baseChange ℂ u) σ = σ b • coordinates E u σ := by
  induction u using TensorProduct.inductionOn with
  | tmul a v =>
    simp [scalarEndomorphism, Algebra.smul_def, mul_left_comm]
  | add u v hu hv => simp [hu, hv, smul_add]

/-- The actual `E`-action preserves the chosen weight-one Hodge structure. -/
theorem scalar_isHodgeMap (P Q : Emb E → Submodule ℂ (ℂ × ℂ))
    (hcompl : ∀ σ, IsCompl (P σ) (Q σ))
    (hconj : ∀ σ v, conjugateBinary v ∈ Q σ ↔ v ∈ P (conjugateEmbedding σ)) (b : E) :
    IsHodgeMap (hodgeStructure E P Q hcompl hconj) (hodgeStructure E P Q hcompl hconj)
      (scalarEndomorphism E b) := by
  intro u hu
  apply (mem_embeddingSubspace E P _).mpr
  intro σ
  rw [coordinates_scalar]
  exact (P σ).smul_mem (σ b) ((mem_embeddingSubspace E P _).mp hu σ)

end

#print axioms hodgeStructure
#print axioms scalar_isHodgeMap

end Mumford.QuaternionHodgeStructure
