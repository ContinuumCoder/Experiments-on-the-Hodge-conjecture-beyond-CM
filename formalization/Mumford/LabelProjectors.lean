import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

/-!
# Three distinct embeddings in the exterior cube (Section 3)

After extension to a splitting field, a component is indexed by the three
embeddings in its tensor positions. The module of component coordinates may
be any rational module. The permutation may transport the vectors within the
components by arbitrary linear maps in addition to permuting the indices.
-/

set_option autoImplicit false

namespace Mumford.LabelProjectors

open scoped BigOperators

abbrev EmbeddingTriple (L : Type*) := Fin 3 → L

abbrev Components (L M : Type*) := EmbeddingTriple L → M

variable {L M : Type*} [AddCommGroup M]

/-- The projector for equality of the embeddings in two tensor positions. -/
def equalPart [DecidableEq L] (i j : Fin 3) (v : Components L M) : Components L M :=
  fun a => if a i = a j then v a else 0

/-- The complement of the equality projector. -/
def removeEqual [DecidableEq L] (i j : Fin 3) (v : Components L M) : Components L M :=
  v - equalPart i j v

/-- The summand indexed by three distinct embeddings. -/
noncomputable def distinctPart (v : Components L M) : Components L M := by
  classical
  exact fun a => if Function.Injective a then v a else 0

theorem injective_iff_three_ne (a : EmbeddingTriple L) :
    Function.Injective a ↔ a 0 ≠ a 1 ∧ a 0 ≠ a 2 ∧ a 1 ≠ a 2 := by
  constructor
  · intro h
    exact ⟨fun he => (by decide : (0 : Fin 3) ≠ 1) (h he),
      fun he => (by decide : (0 : Fin 3) ≠ 2) (h he),
      fun he => (by decide : (1 : Fin 3) ≠ 2) (h he)⟩
  · rintro ⟨h01, h02, h12⟩ i j hij
    fin_cases i <;> fin_cases j
    all_goals first
    | rfl
    | exact (h01 hij).elim
    | exact (h01 hij.symm).elim
    | exact (h02 hij).elim
    | exact (h02 hij.symm).elim
    | exact (h12 hij).elim
    | exact (h12 hij.symm).elim

/-- The product of the three complementary equality projectors in the paper. -/
theorem distinctPart_eq_product [DecidableEq L] (v : Components L M) :
    distinctPart v =
      removeEqual 1 2 (removeEqual 0 2 (removeEqual 0 1 v)) := by
  classical
  funext a
  by_cases h01 : a 0 = a 1 <;> by_cases h02 : a 0 = a 2 <;> by_cases h12 : a 1 = a 2 <;>
    simp [distinctPart, injective_iff_three_ne, removeEqual, equalPart, h01, h02, h12]

theorem distinctPart_idempotent (v : Components L M) :
    distinctPart (distinctPart v) = distinctPart v := by
  classical
  funext a
  by_cases ha : Function.Injective a <;> simp [distinctPart, ha]

theorem injective_comp_perm_iff (a : EmbeddingTriple L) (σ : Equiv.Perm (Fin 3)) :
    Function.Injective (a ∘ σ) ↔ Function.Injective a := by
  refine ⟨?_, fun h => h.comp σ.injective⟩
  intro h i j hij
  have hb : (a ∘ σ) (σ.symm i) = (a ∘ σ) (σ.symm j) := by
    simpa [Function.comp_def] using hij
  simpa using congrArg σ (h hb)

section Alternator

variable [Module ℚ M]

/-- The normalized alternator on component coordinates. The transport sends
the component with label a ∘ σ into the one with label a. -/
noncomputable def alternator
    (transport : Equiv.Perm (Fin 3) → EmbeddingTriple L → M →ₗ[ℚ] M)
    (v : Components L M) : Components L M :=
  fun a => (1 / 6 : ℚ) •
    ∑ σ : Equiv.Perm (Fin 3),
      (Equiv.Perm.sign σ : ℤ) • transport σ a (v (a ∘ σ))

/-- Permuting the positions preserves distinctness, so the distinct-label
projector commutes with antisymmetrization even with component transports. -/
theorem distinctPart_commutes_alternator
    (transport : Equiv.Perm (Fin 3) → EmbeddingTriple L → M →ₗ[ℚ] M)
    (v : Components L M) :
    distinctPart (alternator transport v) = alternator transport (distinctPart v) := by
  classical
  funext a
  simp only [distinctPart, alternator, injective_comp_perm_iff]
  by_cases ha : Function.Injective a <;> simp [ha]

end Alternator

/-- Add the three weights and the two elliptic weights, then apply the Tate
twist (2). The compact and elliptic Hodge types cancel at the chosen label
and at its conjugate. -/
def normalizedBidegree (active compact elliptic : ℤ × ℤ) : ℤ × ℤ :=
  (active.1 + 2 * compact.1 + 2 * elliptic.1 - 2,
   active.2 + 2 * compact.2 + 2 * elliptic.2 - 2)

theorem normalizedBidegree_at_two_embeddings (active : ℤ × ℤ) :
    normalizedBidegree active (0, 1) (1, 0) = active ∧
      normalizedBidegree active (1, 0) (0, 1) = active := by
  constructor <;> apply Prod.ext <;> simp [normalizedBidegree]

end Mumford.LabelProjectors
