import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.Matrix.BaseChange
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The separability projector in Section 3

The tensor of a basis and its trace dual is defined over the ground field.
Under a pair of embeddings into a splitting field it evaluates to the
indicator that the two embeddings agree. This identifies the masks in
`LabelProjectors` with evaluations of an element of the actual tensor algebra.
-/

namespace Mumford.SeparabilityTensor

open Algebra Matrix Module
open scoped TensorProduct
open Classical

variable {k L Ω ι : Type*} [Field k] [Field L] [Algebra k L]
  [FiniteDimensional k L] [Algebra.IsSeparable k L] [Fintype ι] [DecidableEq ι]

/-- The tensor made from a basis and its trace dual. -/
noncomputable def separabilityTensor (b : Basis ι k L) : L ⊗[k] L :=
  ∑ i, (b i) ⊗ₜ[k] (b.traceDual i)

variable [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]

/-- The trace-dual tensor has value one on the diagonal of the split product
and zero off the diagonal. -/
theorem separabilityTensor_evaluate (b : Basis ι k L) (σ τ : L →ₐ[k] Ω) :
    Algebra.TensorProduct.lift σ τ (fun _ _ => Commute.all _ _) (separabilityTensor b) =
      if σ = τ then 1 else 0 := by
  let M := Algebra.embeddingsMatrix k Ω b
  let N := Algebra.embeddingsMatrix k Ω b.traceDual
  have hMN : M * Nᵀ = 1 := by
    ext i j
    change (∑ s : L →ₐ[k] Ω, s (b i) * s (b.traceDual j)) = (1 : Matrix ι ι Ω) i j
    simp only [← map_mul, ← trace_eq_sum_embeddings, b.trace_mul_traceDual,
      Matrix.one_apply]
    split <;> simp_all
  let e : ι ≃ (L →ₐ[k] Ω) := Fintype.equivOfCardEq (by
    rw [AlgHom.card, Module.finrank_eq_card_basis b])
  have hNM : Nᵀ * M = 1 := (Matrix.mul_eq_one_comm_of_equiv e).mp hMN
  calc
    _ = (Nᵀ * M) τ σ := by
      simp [separabilityTensor, Matrix.mul_apply, M, N, mul_comm]
    _ = _ := by
      rw [hNM, Matrix.one_apply]
      by_cases h : σ = τ
      · subst τ; simp
      · simp [h, Ne.symm h]

end Mumford.SeparabilityTensor
