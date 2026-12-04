import Mumford.ExteriorTensor

/-! # The character and sign selections in the cyclic-cover quotient

The four matching deck rotations act on a pure tensor by the products of
the two eigenvalues. Fixing this tensor forces the four eigenvalues to
match the inverse elliptic eigenvalue. The residual permutations act on
odd-degree factors with the sign action, whose fixed tensors come from
the exterior power.
-/

namespace Mumford.DeckTensor

noncomputable section

open Module
open scoped TensorProduct

variable {K : Type*} [Field K]
variable {V : Fin 5 → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

def matchingRotation (ρ : ∀ i, Module.End K (V i)) (j : Fin 4) : Module.End K (⨂[K] i, V i) :=
  PiTensorProduct.map (fun i => if i = j.castSucc ∨ i = Fin.last 4 then ρ i else LinearMap.id)

theorem matchingRotation_tprod (ρ : ∀ i, Module.End K (V i)) (v : ∀ i, V i)
    (chi : Fin 5 → K) (hchi : ∀ i, ρ i (v i) = chi i • v i) (j : Fin 4) :
    matchingRotation ρ j (PiTensorProduct.tprod K v) = (chi j.castSucc * chi (Fin.last 4)) • PiTensorProduct.tprod K v := by
  let c (i : Fin 5) := if i = j.castSucc ∨ i = Fin.last 4 then chi i else 1
  have hc (i : Fin 5) : (if i = j.castSucc ∨ i = Fin.last 4 then ρ i else LinearMap.id) (v i) = c i • v i := by
    change (if i = j.castSucc ∨ i = Fin.last 4 then ρ i else LinearMap.id) (v i) =
      (if i = j.castSucc ∨ i = Fin.last 4 then chi i else 1) • v i
    by_cases hi : i = j.castSucc ∨ i = Fin.last 4
    · rw [ite_eq_left hi, ite_eq_left hi, hchi]
    · rw [ite_eq_right hi, ite_eq_right hi, LinearMap.id_apply, one_smul]
  rw [matchingRotation, PiTensorProduct.map_tprod]
  rw [funext hc]
  rw [MultilinearMap.map_smul_univ]
  have hprod : (∏ i, c i) = chi j.castSucc * chi (Fin.last 4) := by
    have hm : Fin.last 4 ∈ Finset.univ.erase j.castSucc :=
      Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last j).symm, Finset.mem_univ _⟩
    have he : (∏ i ∈ (Finset.univ.erase j.castSucc |>.erase (Fin.last 4)), c i) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hne := Finset.mem_erase.mp hi
      exact ite_eq_right (not_or.mpr ⟨(Finset.mem_erase.mp hne.2).1, hne.1⟩)
    calc
      (∏ i, c i) = c j.castSucc * ∏ i ∈ Finset.univ.erase j.castSucc, c i :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ j.castSucc)).symm
      _ = c j.castSucc * (c (Fin.last 4) * ∏ i ∈ (Finset.univ.erase j.castSucc |>.erase (Fin.last 4)), c i) := by
        rw [Finset.mul_prod_erase _ _ hm]
      _ = _ := by
        rw [he, mul_one]
        simp only [c, true_or, or_true, ↓reduceIte]
  simp only [RingHom.id_apply,hprod]

/-- The primitive matching characters on the four cover factors must be
the same inverse character. -/
theorem matching_fixed_iff (ρ : ∀ i, Module.End K (V i)) (v : ∀ i, V i)
    (chi : Fin 5 → K) (hchi : ∀ i, ρ i (v i) = chi i • v i)
    (hv : PiTensorProduct.tprod K v ≠ 0) (hμ : chi (Fin.last 4) ≠ 0) :
    (∀ j, matchingRotation ρ j (PiTensorProduct.tprod K v) = PiTensorProduct.tprod K v) ↔
      ∀ j : Fin 4, chi j.castSucc = (chi (Fin.last 4))⁻¹ := by
  constructor
  · intro h j
    have he := h j
    rw [matchingRotation_tprod ρ v chi hchi j] at he
    have hh : chi j.castSucc * chi (Fin.last 4) = 1 :=
      smul_left_injective K hv (he.trans (one_smul K _).symm)
    calc
      chi j.castSucc = (chi j.castSucc * chi (Fin.last 4)) * (chi (Fin.last 4))⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hμ, mul_one]
      _ = _ := by rw [hh, one_mul]
  · intro h j
    rw [matchingRotation_tprod ρ v chi hchi j, h j, inv_mul_cancel₀ hμ, one_smul]

section Sign

variable {W : Type*} [AddCommGroup W] [Module K W]

def signedPermutation (n : ℕ) (σ : Equiv.Perm (Fin n)) : Module.End K (⨂[K]^n W) :=
  Equiv.Perm.sign σ • (PiTensorProduct.reindex K (fun _ : Fin n => W) σ.symm).toLinearMap

theorem alternatingSection_wedge_eq_signedAverage (n : ℕ) (z : ⨂[K]^n W) :
    ExteriorTensor.alternatingSection K W n (ExteriorTensor.wedge K W n z) =
      (n.factorial : K)⁻¹ • ∑ σ : Equiv.Perm (Fin n), signedPermutation n σ z := by
  have h : (ExteriorTensor.alternatingSection K W n).comp (ExteriorTensor.wedge K W n) =
      (n.factorial : K)⁻¹ • ∑ σ : Equiv.Perm (Fin n), signedPermutation n σ := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, ExteriorTensor.wedge_tprod, ExteriorTensor.alternatingSection,
      LinearMap.smul_apply, exteriorPower.toTensorPower_apply_ιMulti, LinearMap.sum_apply, signedPermutation]
    apply congrArg ((n.factorial : K)⁻¹ • ·)
    refine Finset.sum_congr rfl fun σ _ => ?_
    change _ = Equiv.Perm.sign σ • (PiTensorProduct.reindex K (fun _ : Fin n => W) σ.symm) (PiTensorProduct.tprod K v)
    rw [PiTensorProduct.reindex_tprod, Equiv.symm_symm]
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply] using DFunLike.congr_fun h z

/-- A tensor fixed by all signed permutations is in the image of the
actual exterior-power section. In §2.1 the three cover factors have odd
cohomological degree, which is the source of the sign. -/
theorem signed_fixed_mem_exterior [CharZero K] (n : ℕ) (z : ⨂[K]^n W)
    (hz : ∀ σ : Equiv.Perm (Fin n), signedPermutation n σ z = z) :
    z ∈ LinearMap.range (ExteriorTensor.alternatingSection K W n) := by
  refine ⟨ExteriorTensor.wedge K W n z, ?_⟩
  rw [alternatingSection_wedge_eq_signedAverage, Finset.sum_congr rfl (fun σ _ => hz σ), Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul K,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

end Sign

end

end Mumford.DeckTensor
