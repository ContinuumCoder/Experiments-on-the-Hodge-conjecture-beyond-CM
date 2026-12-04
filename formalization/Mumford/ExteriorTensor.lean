import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.Tactic

/-! # The exterior algebra as a split summand of tensor powers

In characteristic zero, the degree `n` wedge map splits by the alternating
sum divided by `n!`. The splitting is natural for the same linear map
acting in every tensor position. This is the passage from tensor
invariants to all cohomological degrees in §4.
-/

namespace Mumford.ExteriorTensor

noncomputable section

open Module
open scoped TensorProduct

variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V]

def wedge (n : ℕ) : ⨂[K]^n V →ₗ[K] ⋀[K]^n V :=
  PiTensorProduct.lift (exteriorPower.ιMulti K n).toMultilinearMap

@[simp] theorem wedge_tprod (n : ℕ) (v : Fin n → V) : wedge K V n (PiTensorProduct.tprod K v) =
    exteriorPower.ιMulti K n v := by
  rw [wedge, PiTensorProduct.lift.tprod]
  rfl

def alternatingSection (n : ℕ) : (⋀[K]^n V) →ₗ[K] ⨂[K]^n V :=
  (n.factorial : K)⁻¹ • exteriorPower.toTensorPower K V n

theorem wedge_toTensorPower (n : ℕ) (w : ⋀[K]^n V) :
    wedge K V n (exteriorPower.toTensorPower K V n w) = n.factorial • w := by
  let a := exteriorPower.ιMulti K n (M := V)
  let t := PiTensorProduct.tprod K (s := fun _ : Fin n => V)
  have hw : (wedge K V n).compMultilinearMap t = a.toMultilinearMap := by
    apply MultilinearMap.ext
    intro v
    exact wedge_tprod K V n v
  have hAlt := (wedge K V n).compMultilinearMap_alternatization t
  rw [hw, AlternatingMap.coe_alternatization, Fintype.card_fin] at hAlt
  have h : (wedge K V n).comp (exteriorPower.toTensorPower K V n) = n.factorial • LinearMap.id := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    have hv := congrArg (fun f : V [⋀^Fin n]→ₗ[K] (⋀[K]^n V) => f v) hAlt.symm
    simpa only [exteriorPower.toTensorPower, LinearMap.comp_apply,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, LinearMap.compAlternatingMap_apply,
      AlternatingMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, a] using hv
  exact DFunLike.congr_fun h w

@[simp] theorem wedge_alternatingSection [CharZero K] (n : ℕ) (w : ⋀[K]^n V) :
    wedge K V n (alternatingSection K V n w) = w := by
  have hn : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [alternatingSection, LinearMap.smul_apply, map_smul, wedge_toTensorPower,
    ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hn, one_smul]

theorem alternatingSection_natural {W : Type*} [AddCommGroup W] [Module K W]
    (n : ℕ) (T : V →ₗ[K] W) (w : ⋀[K]^n V) :
    alternatingSection K W n (exteriorPower.map n T w) =
      PiTensorProduct.map (fun _ : Fin n => T) (alternatingSection K V n w) := by
  have hcomp : (alternatingSection K W n).comp (exteriorPower.map n T) =
      (PiTensorProduct.map (fun _ : Fin n => T)).comp (alternatingSection K V n) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    simp [alternatingSection, Function.comp_def]
  exact DFunLike.congr_fun hcomp w

variable {F W ι : Type*} [Field F] [AddCommGroup W] [Module F W] [LinearOrder ι] [Algebra F K]

/-- Scalar extension of exterior powers using the wedge bases. -/
def exteriorBaseChange (n : ℕ) (b : Basis ι F W) :
    (⋀[K]^n (K ⊗[F] W)) ≃ₗ[K] K ⊗[F] (⋀[F]^n W) :=
  ((b.baseChange K).exteriorPower n).equiv ((b.exteriorPower n).baseChange K) (Equiv.refl _)

@[simp] theorem exteriorBaseChange_wedgeBasis (n : ℕ) (b : Basis ι F W)
    (s : Set.powersetCard ι n) : exteriorBaseChange K n b ((b.baseChange K).exteriorPower n s) =
    (1 : K) ⊗ₜ[F] (b.exteriorPower n s) := by
  rw [exteriorBaseChange, Basis.equiv_apply, Equiv.refl_apply, Basis.baseChange_apply]

private def exteriorScalarInclusion (n : ℕ) : W [⋀^Fin n]→ₗ[F] (⋀[K]^n (K ⊗[F] W)) where
  __ := ((exteriorPower.ιMulti K n).toMultilinearMap.restrictScalars F).compLinearMap
    (fun _ => TensorProduct.mk F K W 1)
  map_eq_zero_of_eq' _ _ _ hij hne :=
    (exteriorPower.ιMulti K n).map_eq_zero_of_eq _ (congrArg (fun v : W => (1 : K) ⊗ₜ[F] v) hij) hne

private def exteriorScalarLift (n : ℕ) : (K ⊗[F] (⋀[F]^n W)) →ₗ[K] (⋀[K]^n (K ⊗[F] W)) :=
  (exteriorPower.alternatingMapLinearEquiv (exteriorScalarInclusion K n)).liftBaseChange K

private theorem exteriorScalarLift_wedge (n : ℕ) (c : K) (v : Fin n → W) :
    exteriorScalarLift K n (c ⊗ₜ[F] exteriorPower.ιMulti F n v) =
      c • exteriorPower.ιMulti K n (fun i => (1 : K) ⊗ₜ[F] v i) := by
  simp only [exteriorScalarLift, LinearMap.liftBaseChange_tmul,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- The change-of-scalars equivalence sends a wedge of unchanged vectors
to the scalar extension of their wedge over the ground field. -/
theorem exteriorBaseChange_wedge (n : ℕ) (b : Basis ι F W) (v : Fin n → W) :
    exteriorBaseChange K n b (exteriorPower.ιMulti K n (fun i => (1 : K) ⊗ₜ[F] v i)) =
      (1 : K) ⊗ₜ[F] exteriorPower.ιMulti F n v := by
  have hl : exteriorScalarLift K n = (exteriorBaseChange K n b).symm.toLinearMap := by
    apply ((b.exteriorPower n).baseChange K).ext
    intro s
    change exteriorScalarLift K n ((b.exteriorPower n).baseChange K s) = _
    simp only [Basis.baseChange_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      exteriorScalarLift_wedge, one_smul]
    apply (exteriorBaseChange K n b).injective
    change exteriorBaseChange K n b
        (exteriorPower.ιMulti K n (fun i => (1 : K) ⊗ₜ[F] (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s) i)) =
      exteriorBaseChange K n b ((exteriorBaseChange K n b).symm
        ((1 : K) ⊗ₜ[F] exteriorPower.ιMulti F n (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s)))
    rw [LinearEquiv.apply_symm_apply]
    have h := exteriorBaseChange_wedgeBasis K n b s
    rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      exteriorPower.ιMulti_family] at h
    have he : ((b.baseChange K) ∘ Set.powersetCard.ofFinEmbEquiv.symm s) =
        (fun i => (1 : K) ⊗ₜ[F] (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s) i) :=
      funext (fun i => Basis.baseChange_apply K b _)
    rw [he] at h
    exact h
  have h := exteriorScalarLift_wedge (F := F) K n 1 v
  rw [hl, one_smul] at h
  change (exteriorBaseChange K n b).symm ((1 : K) ⊗ₜ[F] exteriorPower.ιMulti F n v) = _ at h
  exact (congrArg (exteriorBaseChange K n b) h.symm).trans (LinearEquiv.apply_symm_apply _ _)

end

end Mumford.ExteriorTensor
