import Mathlib.LinearAlgebra.TensorPower.Symmetric
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.Tactic

/-! # The symmetric-power summand of a tensor power

The characteristic-zero unsigned average gives the split inclusion of
the actual symmetric tensor power. This is the symmetric-power step of
the effective Tate twist construction in §6.
-/

namespace Mumford.SymmetricSection

noncomputable section

open scoped TensorProduct

variable {K : Type} {U : Type*} [Field K] [AddCommGroup U] [Module K U]

private def permute (n : ℕ) (σ : Equiv.Perm (Fin n)) : Module.End K (⨂[K]^n U) :=
  (PiTensorProduct.reindex K (fun _ : Fin n => U) σ.symm).toLinearMap

@[simp] private theorem permute_tprod (n : ℕ) (σ : Equiv.Perm (Fin n)) (v : Fin n → U) :
    permute n σ (PiTensorProduct.tprod K v) = PiTensorProduct.tprod K (fun i => v (σ i)) := by
  change (PiTensorProduct.reindex K (fun _ : Fin n => U) σ.symm) (PiTensorProduct.tprod K v) = _
  rw [PiTensorProduct.reindex_tprod, Equiv.symm_symm]

def average (n : ℕ) : Module.End K (⨂[K]^n U) :=
  (n.factorial : K)⁻¹ • ∑ σ : Equiv.Perm (Fin n), permute n σ

private theorem average_permutation (n : ℕ) (σ : Equiv.Perm (Fin n)) (v : Fin n → U) :
    average n (PiTensorProduct.tprod K (fun i => v (σ i))) = average n (PiTensorProduct.tprod K v) := by
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, permute_tprod]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => PiTensorProduct.tprod K (fun i => v (τ i)))

private theorem average_respects (n : ℕ) (x y : ⨂[K]^n U)
    (h : addConGen (SymmetricPower.Rel K (Fin n) U) x y) : average n x = average n y := by
  induction h with
  | of x y h => cases h with
    | perm σ v => exact (average_permutation n σ v).symm
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

/-- Normalized symmetrization descends to Mathlib's symmetric tensor power. -/
def sectionMap (n : ℕ) : Sym[K]^n U →ₗ[K] ⨂[K]^n U where
  __ := AddCon.lift _ (average n).toAddMonoidHom (average_respects n)
  map_smul' k x := by
    obtain ⟨v, rfl⟩ := AddCon.mk'_surjective x
    change average n (k • v) = k • average n v
    exact map_smul _ _ _

@[simp] theorem sectionMap_mk (n : ℕ) (x : ⨂[K]^n U) :
    sectionMap n (SymmetricPower.mk K (Fin n) U x) = average n x := rfl

theorem mk_sectionMap [CharZero K] (n : ℕ) (x : Sym[K]^n U) :
    SymmetricPower.mk K (Fin n) U (sectionMap n x) = x := by
  let mk := SymmetricPower.mk K (Fin n) U
  have h : mk.comp (average n) = mk := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    change mk (average n (PiTensorProduct.tprod K v)) = mk (PiTensorProduct.tprod K v)
    simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, permute_tprod]
    have hperm (σ : Equiv.Perm (Fin n)) :
        mk (PiTensorProduct.tprod K (fun i => v (σ i))) = mk (PiTensorProduct.tprod K v) :=
      SymmetricPower.tprod_equiv σ v
    rw [Finset.sum_congr rfl (fun σ _ => hperm σ), Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul K,
      inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  obtain ⟨v, rfl⟩ := (LinearMap.range_eq_top.mp (SymmetricPower.range_mk K (Fin n) U)) x
  rw [sectionMap_mk]
  exact DFunLike.congr_fun h v

theorem average_natural {V : Type*} [AddCommGroup V] [Module K V]
    (n : ℕ) (f : U →ₗ[K] V) (x : ⨂[K]^n U) :
    average n (PiTensorProduct.map (fun _ : Fin n => f) x) =
      PiTensorProduct.map (fun _ : Fin n => f) (average n x) := by
  have h : (average n).comp (PiTensorProduct.map (fun _ : Fin n => f)) =
      (PiTensorProduct.map (fun _ : Fin n => f)).comp (average n) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, PiTensorProduct.map_tprod,
      average, LinearMap.smul_apply, LinearMap.sum_apply, permute_tprod, map_smul, map_sum]
  exact DFunLike.congr_fun h x

theorem sectionMap_injective [CharZero K] (n : ℕ) : Function.Injective (sectionMap n (K := K) (U := U)) :=
  Function.LeftInverse.injective (mk_sectionMap n)

#print axioms mk_sectionMap
#print axioms average_natural

end

end Mumford.SymmetricSection
