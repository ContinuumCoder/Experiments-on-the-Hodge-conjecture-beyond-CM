import Mumford.SymmetricSection
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Inserting invariant determinants in the standard representation

The standard determinant tensor gives an injective equivariant map from
degree `n` to degree `n + 2`. Iterating it realizes the symmetric power
of degree `n` in all larger tensor degrees of the same parity, as used
for the three factors in §6.
-/

namespace Mumford.BinaryTensorPadding

noncomputable section

open Module
open scoped TensorProduct

variable (K : Type) [Field K]

abbrev Standard := Fin 2 → K
abbrev Tensor (n : ℕ) := ⨂[K]^n (Standard K)

def action (A : Matrix (Fin 2) (Fin 2) K) (n : ℕ) : Module.End K (Tensor K n) :=
  PiTensorProduct.map (fun _ : Fin n => A.mulVecLin)

private def basis (n : ℕ) : Basis (Fin n → Fin 2) K (Tensor K n) :=
  Basis.piTensorProduct (fun _ : Fin n => Pi.basisFun K (Fin 2))

def volume : Tensor K 2 :=
  PiTensorProduct.tprod K ![Pi.single 0 1, Pi.single 1 1] -
    PiTensorProduct.tprod K ![Pi.single 1 1, Pi.single 0 1]

private theorem volume_coordinate : (basis K 2).repr (volume K) ![0, 1] = 1 := by
  simp [basis, volume, Basis.piTensorProduct_repr_tprod_apply, Fin.prod_univ_two, Pi.single_apply]

theorem action_volume (A : Matrix (Fin 2) (Fin 2) K) : action K A 2 (volume K) = A.det • volume K := by
  apply (basis K 2).ext_elem
  intro w
  simp only [basis, action, volume, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
    PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply, Pi.basisFun_repr, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.det_fin_two]
  generalize hw₀ : w 0 = i
  generalize hw₁ : w 1 = j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private def join (n m : ℕ) : Tensor K n ⊗[K] Tensor K m ≃ₗ[K] Tensor K (n + m) :=
  TensorPower.mulEquiv

private theorem action_join (A : Matrix (Fin 2) (Fin 2) K) (n m : ℕ) (x : Tensor K n) (y : Tensor K m) :
    action K A (n + m) (join K n m (x ⊗ₜ[K] y)) =
      join K n m (action K A n x ⊗ₜ[K] action K A m y) := by
  induction x using PiTensorProduct.induction_on with
  | add x z hx hz => rw [TensorProduct.add_tmul, map_add, map_add, hx, hz, map_add, TensorProduct.add_tmul, map_add]
  | smul_tprod a v =>
    induction y using PiTensorProduct.induction_on with
    | add y z hy hz => rw [TensorProduct.tmul_add, map_add, map_add, hy, hz, map_add, TensorProduct.tmul_add, map_add]
    | smul_tprod b w =>
      simp only [map_smul, TensorProduct.smul_tmul_smul]
      apply congrArg ((a * b) • ·)
      change action K A (n + m) (TensorPower.mulEquiv (PiTensorProduct.tprod K v ⊗ₜ[K] PiTensorProduct.tprod K w)) = _
      simp only [action, PiTensorProduct.map_tprod, join, ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod]
      congr 1
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

/-- The degree-two determinant insertion on the actual tensor powers. -/
def appendVolume (n : ℕ) : Tensor K n →ₗ[K] Tensor K (n + 2) :=
  (join K n 2).toLinearMap.comp ((TensorProduct.mk K (Tensor K n) (Tensor K 2)).flip (volume K))

theorem appendVolume_injective (n : ℕ) : Function.Injective (appendVolume K n) := by
  intro x y h
  have hxy : x ⊗ₜ[K] volume K = y ⊗ₜ[K] volume K := (join K n 2).injective h
  let f := (basis K 2).coord ![0, 1]
  have hf : f (volume K) = 1 := volume_coordinate K
  have he := congrArg (fun z => TensorProduct.rid K (Tensor K n)
    (TensorProduct.map LinearMap.id f z)) hxy
  simpa only [TensorProduct.map_tmul, LinearMap.id_apply, hf, TensorProduct.rid_tmul, one_smul] using he

theorem appendVolume_equivariant (A : Matrix (Fin 2) (Fin 2) K) (hA : A.det = 1)
    (n : ℕ) (x : Tensor K n) :
    action K A (n + 2) (appendVolume K n x) = appendVolume K n (action K A n x) := by
  change action K A (n + 2) (join K n 2 (x ⊗ₜ[K] volume K)) = _
  rw [action_join, action_volume, hA, one_smul]
  rfl

/-- For every even difference in degrees, the standard tensor power in the
smaller degree embeds equivariantly in the larger one. -/
theorem exists_equivariant_padding (n d : ℕ) :
    ∃ f : Tensor K n →ₗ[K] Tensor K (n + 2 * d), Function.Injective f ∧
      ∀ A : Matrix (Fin 2) (Fin 2) K, A.det = 1 → ∀ x,
        action K A (n + 2 * d) (f x) = f (action K A n x) := by
  induction d with
  | zero => exact ⟨LinearMap.id, fun _ _ h => h, fun _ _ _ => rfl⟩
  | succ d ih =>
    obtain ⟨f, hf, hact⟩ := ih
    refine ⟨(appendVolume K (n + 2 * d)).comp f, (appendVolume_injective K _).comp hf, ?_⟩
    intro A hA x
    change action K A (n + 2 * d + 2) (appendVolume K (n + 2 * d) (f x)) =
      appendVolume K (n + 2 * d) (f (action K A n x))
    rw [appendVolume_equivariant K A hA, hact A hA]

def symmetricAction (A : Matrix (Fin 2) (Fin 2) K) (n : ℕ) : Module.End K (Sym[K]^n (Standard K)) :=
  (SymmetricPower.mk K (Fin n) (Standard K)).comp ((action K A n).comp (SymmetricSection.sectionMap n))

theorem sectionMap_equivariant [CharZero K] (A : Matrix (Fin 2) (Fin 2) K) (n : ℕ)
    (x : Sym[K]^n (Standard K)) :
    action K A n (SymmetricSection.sectionMap n x) =
      SymmetricSection.sectionMap n (symmetricAction K A n x) := by
  change action K A n (SymmetricSection.sectionMap n x) = SymmetricSection.sectionMap n
    (SymmetricPower.mk K (Fin n) (Standard K) (action K A n (SymmetricSection.sectionMap n x)))
  rw [SymmetricSection.sectionMap_mk, action, SymmetricSection.average_natural,
    ← SymmetricSection.sectionMap_mk, SymmetricSection.mk_sectionMap]

/-- Occurrence of the binary symmetric power in every larger degree of
the same parity as an actual special-linear equivariant subspace. -/
theorem symmetricPower_occurs [CharZero K] (n m : ℕ) (hle : n ≤ m) (hparity : n % 2 = m % 2) :
    ∃ f : Sym[K]^n (Standard K) →ₗ[K] Tensor K m, Function.Injective f ∧
      ∀ A : Matrix (Fin 2) (Fin 2) K, A.det = 1 → ∀ x,
        action K A m (f x) = f (symmetricAction K A n x) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = n + 2 * d := ⟨(m - n) / 2, by omega⟩
  obtain ⟨f, hf, hact⟩ := exists_equivariant_padding K n d
  refine ⟨f.comp (SymmetricSection.sectionMap n), hf.comp (SymmetricSection.sectionMap_injective n), ?_⟩
  intro A hA x
  simp only [LinearMap.comp_apply, hact A hA, sectionMap_equivariant]

#print axioms action_volume
#print axioms exists_equivariant_padding
#print axioms symmetricPower_occurs

end

end Mumford.BinaryTensorPadding
