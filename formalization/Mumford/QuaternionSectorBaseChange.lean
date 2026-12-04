import Mumford.QuaternionSector
import Mumford.SeparabilityTensor

/-! # The split basis of the four descended tensor sectors -/

namespace Mumford.QuaternionSector

open Module Algebra Mumford.SeparabilityTensor Mumford.QuaternionTensor
open scoped TensorProduct

noncomputable section

variable {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]

/-- Scalar extension of the written coordinates into the eight split sectors. -/
def sectorEntryExtension (τ : Fin 3 → E →ₐ[K] L) :
    L ⊗[K] TensorModule K E →ₗ[L] (Fin 8 → L) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun r => r •
        { toFun := sectorEntries τ
          map_add' := fun v w => funext (fun i => by fin_cases i <;> simp [sectorEntries])
          map_smul' := fun a v => funext (fun i => by
            fin_cases i <;> simp [sectorEntries, Algebra.smul_def, AlgHom.commutes]) }
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a b => smul_assoc a b _ }

@[simp] theorem sectorEntryExtension_tmul (τ : Fin 3 → E →ₐ[K] L) (a : L) (v : TensorModule K E) :
    sectorEntryExtension τ (a ⊗ₜ[K] v) = a • sectorEntries τ v := rfl

variable [FiniteDimensional K E] [Algebra.IsSeparable K E] [IsAlgClosed L]

private theorem traceDual_sum_embeddings (τ : Fin 3 ≃ (E →ₐ[K] L)) (b : Basis (Fin 3) K E)
    (i j : Fin 3) : (∑ l, τ i (b l) * τ j (b.traceDual l)) = if j = i then 1 else 0 := by
  simpa [separabilityTensor, Equiv.apply_eq_iff_eq, eq_comm] using
    separabilityTensor_evaluate b (τ i) (τ j)

/-- Each matrix coordinate is supplied by the diagonal separability projector
for its distinguished cubic embedding, or by one of the two scalar sectors. -/
theorem sectorEntryExtension_surjective (τ : Fin 3 ≃ (E →ₐ[K] L)) (hE : finrank K E = 3) :
    Function.Surjective (sectorEntryExtension τ) := by
  let b := Module.finBasisOfFinrankEq K E hE
  let e := sectorEntryExtension τ
  let t₀ (i : Fin 3) : L ⊗[K] TensorModule K E :=
    ∑ l, τ i (b l) ⊗ₜ[K] (0, b.traceDual l, 0, 0)
  let t₁ (i : Fin 3) : L ⊗[K] TensorModule K E :=
    ∑ l, τ i (b l) ⊗ₜ[K] (0, 0, b.traceDual l, 0)
  have hs (i j : Fin 3) : (∑ l, τ i (b l) * τ j (b.traceDual l)) = if j = i then 1 else 0 :=
    traceDual_sum_embeddings τ b i j
  have hsingle (i : Fin 8) : ∃ z, e z = Pi.single i 1 := by
    fin_cases i
    · refine ⟨(1 : L) ⊗ₜ[K] (1, 0, 0, 0), ?_⟩
      ext j
      fin_cases j <;> simp [e, sectorEntries, Pi.single_apply]
    · refine ⟨t₀ 0, ?_⟩
      ext j
      fin_cases j <;> simp [t₀, e, sectorEntries, Pi.single_apply, hs]
    · refine ⟨t₀ 1, ?_⟩
      ext j
      fin_cases j <;> simp [t₀, e, sectorEntries, Pi.single_apply, hs]
    · refine ⟨t₀ 2, ?_⟩
      ext j
      fin_cases j <;> simp [t₀, e, sectorEntries, Pi.single_apply, hs]
    · refine ⟨t₁ 2, ?_⟩
      ext j
      fin_cases j <;> simp [t₁, e, sectorEntries, Pi.single_apply, hs]
    · refine ⟨t₁ 1, ?_⟩
      ext j
      fin_cases j <;> simp [t₁, e, sectorEntries, Pi.single_apply, hs]
    · refine ⟨t₁ 0, ?_⟩
      ext j
      fin_cases j <;> simp [t₁, e, sectorEntries, Pi.single_apply, hs]
    · refine ⟨(1 : L) ⊗ₜ[K] (0, 0, 0, 1), ?_⟩
      ext j
      fin_cases j <;> simp [e, sectorEntries, Pi.single_apply]
  intro v
  choose z hz using hsingle
  refine ⟨∑ i, v i • z i, ?_⟩
  change e _ = v
  rw [map_sum]
  ext j
  simp [map_smul, hz, Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite]

/-- The actual scalar extension of the rational tensor sectors is the
full eight-dimensional split tensor space. -/
def sectorEntryEquiv (τ : Fin 3 ≃ (E →ₐ[K] L)) (hE : finrank K E = 3) :
    (L ⊗[K] TensorModule K E) ≃ₗ[L] (Fin 8 → L) := by
  have hd : finrank L (L ⊗[K] TensorModule K E) = finrank L (Fin 8 → L) := by
    simp [Module.finrank_baseChange, TensorModule, Module.finrank_prod, hE]
  have hs := sectorEntryExtension_surjective τ hE
  exact LinearEquiv.ofBijective (sectorEntryExtension τ)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs, hs⟩

private def entryToWord : (Fin 8 → L) ≃ₗ[L] (QuaternionTriple.Word → L) where
  toFun v := v ∘ wordEquiv.symm
  invFun w := w ∘ wordEquiv
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The scalar-extended sector comparison in tensor-word coordinates. -/
def sectorCoordinateEquiv (τ : Fin 3 ≃ (E →ₐ[K] L)) (hE : finrank K E = 3) :
    (L ⊗[K] TensorModule K E) ≃ₗ[L] (QuaternionTriple.Word → L) :=
  (sectorEntryEquiv τ hE).trans entryToWord

@[simp] theorem sectorCoordinateEquiv_tmul (τ : Fin 3 ≃ (E →ₐ[K] L)) (hE : finrank K E = 3)
    (a : L) (v : TensorModule K E) : sectorCoordinateEquiv τ hE (a ⊗ₜ[K] v) = a • sectorCoordinates τ v := rfl

#print axioms sectorEntryEquiv
#print axioms sectorCoordinateEquiv_tmul

end

end Mumford.QuaternionSector
