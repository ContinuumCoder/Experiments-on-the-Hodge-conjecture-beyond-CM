import Mumford.QuaternionSectorBaseChange
import Mathlib.FieldTheory.Galois.Infinite

/-! # Galois descent through the cubic labels of the tensor standard -/

namespace Mumford.QuaternionSector

open Module QuaternionTriple QuaternionTensor
open scoped TensorProduct

noncomputable section

variable {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]

/-- Permutation of cubic embeddings induced by a coefficient automorphism. -/
def embeddingPerm (τ : Fin 3 ≃ (E →ₐ[K] L)) (σ : L ≃ₐ[K] L) : Equiv.Perm (Fin 3) where
  toFun i := τ.symm (σ.toAlgHom.comp (τ i))
  invFun i := τ.symm (σ.symm.toAlgHom.comp (τ i))
  left_inv i := by apply τ.injective; ext x; simp
  right_inv i := by apply τ.injective; ext x; simp

theorem embeddingPerm_apply (τ : Fin 3 ≃ (E →ₐ[K] L)) (σ : L ≃ₐ[K] L) (i : Fin 3) (v : E) :
    σ (τ i v) = τ (embeddingPerm τ σ i) v := by simp [embeddingPerm]

private def singleWord (i : Fin 3) : Word := fun j => if j = i then 1 else 0

private theorem wordCases (x : Word) : x = 0 ∨ x = (fun _ => 1) ∨
    (∃ i, x = singleWord i) ∨ (∃ i, x = complement (singleWord i)) := by
  revert x
  decide

private theorem reorder_singleWord (π : Equiv.Perm (Fin 3)) (i : Fin 3) :
    reorder π (singleWord i) = singleWord (π.symm i) := by
  funext j
  have h : π j = i ↔ j = π.symm i :=
    ⟨fun h => π.injective (h.trans (π.apply_symm_apply i).symm), fun h => (congrArg π h).trans (π.apply_symm_apply i)⟩
  simp [reorder, singleWord, h]

private theorem singleWord_eq_words (i : Fin 3) :
    singleWord i = words (Fin.castLE (by decide : 4 ≤ 8) i.succ) := by
  revert i
  decide

private theorem sectorCoordinates_singleWord (τ : Fin 3 → E →ₐ[K] L) (v : TensorModule K E) (i : Fin 3) :
    sectorCoordinates τ v (singleWord i) = τ i v.2.1 := by
  rw [singleWord_eq_words, sectorCoordinates_words]
  fin_cases i <;> rfl

private theorem sectorCoordinates_complement_singleWord
    (τ : Fin 3 → E →ₐ[K] L) (v : TensorModule K E) (i : Fin 3) :
    sectorCoordinates τ v (complement (singleWord i)) = τ i v.2.2.1 := by
  rw [singleWord_eq_words, complement_words, sectorCoordinates_words]
  fin_cases i <;> rfl

/-- The semilinear action of the Galois group over the quadratic field. -/
def sectorGaloisAction (τ : Fin 3 ≃ (E →ₐ[K] L)) (σ : L ≃ₐ[K] L) :
    (Word → L) →ₛₗ[σ.toRingHom] (Word → L) where
  toFun v x := σ (v (reorder (embeddingPerm τ σ) x))
  map_add' v w := by funext x; exact σ.map_add _ _
  map_smul' a v := by funext x; exact σ.map_mul _ _

theorem sectorGaloisAction_coordinates (τ : Fin 3 ≃ (E →ₐ[K] L)) (σ : L ≃ₐ[K] L) (v : TensorModule K E) :
    sectorGaloisAction τ σ (sectorCoordinates τ v) = sectorCoordinates τ v := by
  funext x
  rcases wordCases x with (rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
  · change σ (sectorCoordinates τ v 0) = sectorCoordinates τ v 0
    rw [show (0 : Word) = words 0 by decide, sectorCoordinates_words]
    exact σ.commutes _
  · change σ (sectorCoordinates τ v (fun _ => 1)) = sectorCoordinates τ v (fun _ => 1)
    rw [show (fun _ => 1 : Word) = words 7 by decide, sectorCoordinates_words]
    exact σ.commutes _
  · change σ (sectorCoordinates τ v (reorder (embeddingPerm τ σ) (singleWord i))) = _
    rw [reorder_singleWord, sectorCoordinates_singleWord, sectorCoordinates_singleWord,
      embeddingPerm_apply, Equiv.apply_symm_apply]
  · have h : reorder (embeddingPerm τ σ) (complement (singleWord i)) =
        complement (reorder (embeddingPerm τ σ) (singleWord i)) := rfl
    change σ (sectorCoordinates τ v (reorder (embeddingPerm τ σ) (complement (singleWord i)))) = _
    rw [h, reorder_singleWord, sectorCoordinates_complement_singleWord, sectorCoordinates_complement_singleWord,
      embeddingPerm_apply, Equiv.apply_symm_apply]

variable [FiniteDimensional K E] [Algebra.IsSeparable K E] [IsAlgClosed L] [IsGalois K L]

/-- The actual four-sector model is exactly the fixed space of the
coefficient and label action over its quadratic ground field. -/
theorem mem_sectorCoordinates_range_iff_fixed (τ : Fin 3 ≃ (E →ₐ[K] L)) (hE : finrank K E = 3)
    (x : Word → L) : x ∈ LinearMap.range (sectorCoordinateMap τ) ↔
      ∀ σ : L ≃ₐ[K] L, sectorGaloisAction τ σ x = x := by
  constructor
  · rintro ⟨v, rfl⟩ σ
    exact sectorGaloisAction_coordinates τ σ v
  · intro hx
    have hd : finrank K (TensorModule K E) = 8 := by simp [TensorModule, Module.finrank_prod, hE]
    let b := Module.finBasisOfFinrankEq K (TensorModule K E) hd
    let e := sectorCoordinateEquiv τ hE
    let c := (b.baseChange L).map e
    have hc (i : Fin 8) : c i = sectorCoordinates τ (b i) := by
      simp only [c, Basis.map_apply, Basis.baseChange_apply, e, sectorCoordinateEquiv_tmul, one_smul]
    have hcσ (σ : L ≃ₐ[K] L) (i : Fin 8) : sectorGaloisAction τ σ (c i) = c i := by
      rw [hc, sectorGaloisAction_coordinates]
    let a (i : Fin 8) := c.repr x i
    have ha (σ : L ≃ₐ[K] L) : ∀ i, σ (a i) = a i := by
      have h : (∑ i, σ (a i) • c i) = ∑ i, a i • c i := calc
        _ = sectorGaloisAction τ σ (∑ i, a i • c i) := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [map_smulₛₗ, hcσ]
          rfl
        _ = _ := by rw [c.sum_repr x, hx σ]
      intro i
      simpa [map_sum, map_smul, Basis.repr_self, Finsupp.single_apply] using congrArg (fun z => c.repr z i) h
    have hk (i : Fin 8) : ∃ r : K, algebraMap K L r = a i :=
      (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (a i)).2 (fun σ => ha σ i)
    choose r hr using hk
    refine ⟨∑ i, r i • b i, ?_⟩
    calc
      sectorCoordinateMap τ (∑ i, r i • b i) = ∑ i, a i • c i := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, hc, ← hr]
        change r i • sectorCoordinates τ (b i) = algebraMap K L (r i) • sectorCoordinates τ (b i)
        rw [IsScalarTower.algebraMap_smul]
      _ = x := c.sum_repr x

#print axioms mem_sectorCoordinates_range_iff_fixed

end

end Mumford.QuaternionSector
