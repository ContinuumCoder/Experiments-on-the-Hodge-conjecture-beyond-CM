import Mumford.CorestrictionStandard
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Descent for the quadratic conjugation of the tensor standard -/

namespace Mumford.QuadraticSemilinearDescent

open Module
open scoped TensorProduct

noncomputable section

variable {k K V : Type*} [Field k] [CharZero k] [Field K] [Algebra k K]
  [AddCommGroup V] [Module K V] [Module k V] [IsScalarTower k K V]

variable (g : K ≃ₐ[k] K)

private def asGroundLinear (J : V →ₛₗ[g.toRingHom] V) : V →ₗ[k] V where
  toFun := J
  map_add' := map_add J
  map_smul' a x := by
    change J (a • x) = a • J x
    rw [← IsScalarTower.algebraMap_smul K a x, map_smulₛₗ]
    change g (algebraMap k K a) • J x = a • J x
    rw [g.commutes, IsScalarTower.algebraMap_smul]

def fixedVectors (J : V →ₛₗ[g.toRingHom] V) : Submodule k V := (asGroundLinear g J - LinearMap.id).ker

@[simp] theorem mem_fixedVectors (J : V →ₛₗ[g.toRingHom] V) (x : V) :
    x ∈ fixedVectors g J ↔ J x = x := by
  change J x - x = 0 ↔ J x = x
  exact sub_eq_zero

variable (J : V →ₛₗ[g.toRingHom] V) (hJ : Function.Involutive J)

private def averaging : V →ₗ[k] fixedVectors g J :=
  ((1 / 2 : k) • (LinearMap.id + asGroundLinear g J)).codRestrict (fixedVectors g J) fun x => by
    apply (mem_fixedVectors g J _).mpr
    change J ((1 / 2 : k) • (x + J x)) = (1 / 2 : k) • (x + J x)
    rw [show J ((1 / 2 : k) • (x + J x)) = (1 / 2 : k) • J (x + J x) from
      (asGroundLinear g J).map_smul _ _, map_add, hJ x, add_comm (J x)]

private theorem averaging_apply (x : V) : (averaging g J hJ x).val = (1 / 2 : k) • (x + J x) := rfl

private theorem half_add_half (x : V) : (1 / 2 : k) • x + (1 / 2 : k) • x = x := by
  rw [← add_smul, show (1 / 2 : k) + 1 / 2 = 1 by ring, one_smul]

private theorem averaging_fixed (x : fixedVectors g J) : averaging g J hJ x.val = x := by
  apply Subtype.ext
  rw [averaging_apply, (mem_fixedVectors g J _).mp x.property, smul_add, half_add_half]

private theorem averaging_anti (x : V) (hx : J x = -x) : averaging g J hJ x = 0 := by
  apply Subtype.ext
  rw [averaging_apply, hx, add_neg_cancel, smul_zero]
  rfl

private theorem conjugate_smul_inverse (a : K) (ha : g a = -a) (x : V) :
    J (a⁻¹ • x) = -(a⁻¹ • J x) := by
  rw [map_smulₛₗ]
  change g a⁻¹ • J x = -(a⁻¹ • J x)
  rw [map_inv₀, ha, inv_neg, neg_smul]

/-- A semilinear involution with a nonzero anti-invariant scalar gives
two copies of its fixed space after restriction to the ground field. -/
def fixedPairEquiv (a : K) (ha : a ≠ 0) (hc : g a = -a) :
    V ≃ₗ[k] (fixedVectors g J × fixedVectors g J) := by
  let A : V →ₗ[k] V := ((a⁻¹ : K) • (LinearMap.id : V →ₗ[K] V)).restrictScalars k
  let P := (averaging g J hJ).prod ((averaging g J hJ).comp A)
  let Q : (fixedVectors g J × fixedVectors g J) →ₗ[k] V :=
    (fixedVectors g J).subtype.coprod
      (((a : K) • (LinearMap.id : V →ₗ[K] V)).restrictScalars k ∘ₗ (fixedVectors g J).subtype)
  have hinv (x : V) : Q (P x) = x := by
    change (averaging g J hJ x).val + a • (averaging g J hJ (a⁻¹ • x)).val = x
    rw [averaging_apply, averaging_apply, conjugate_smul_inverse g J a hc, smul_comm a (1 / 2 : k),
      ← smul_add, smul_add a, smul_neg, smul_smul, smul_smul, mul_inv_cancel₀ ha, one_smul, one_smul]
    rw [show x + J x + (x + -J x) = x + x by abel, smul_add, half_add_half]
  have hback (v : fixedVectors g J × fixedVectors g J) : P (Q v) = v := by
    rcases v with ⟨u, w⟩
    have hu : J u.val = u.val := (mem_fixedVectors g J _).mp u.property
    have hw : J w.val = w.val := (mem_fixedVectors g J _).mp w.property
    have hn : J (a • w.val) = -(a • w.val) := by
      rw [map_smulₛₗ]
      change g a • J w.val = -(a • w.val)
      rw [hc, hw, neg_smul]
    have h'n : J (a⁻¹ • u.val) = -(a⁻¹ • u.val) := by rw [conjugate_smul_inverse g J a hc, hu]
    apply Prod.ext
    · change averaging g J hJ (u.val + a • w.val) = u
      rw [map_add, averaging_fixed, averaging_anti g J hJ _ hn, add_zero]
    · change averaging g J hJ (a⁻¹ • (u.val + a • w.val)) = w
      rw [smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul, map_add,
        averaging_anti g J hJ _ h'n, averaging_fixed, zero_add]
  exact LinearEquiv.ofLinearMap P Q (LinearMap.ext hback) (LinearMap.ext hinv)

@[simp] theorem fixedPairEquiv_symm_apply (a : K) (ha : a ≠ 0) (hc : g a = -a)
    (v : fixedVectors g J × fixedVectors g J) :
    (fixedPairEquiv g J hJ a ha hc).symm v = v.1.val + a • v.2.val := rfl

/-- Multiplication descends the standard to the actual fixed vectors. -/
def fixedTensorMap : K ⊗[k] fixedVectors g J →ₗ[K] V :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a => a • (fixedVectors g J).subtype
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a b => mul_smul a b _ }

omit [CharZero k] in
@[simp] theorem fixedTensorMap_tmul (a : K) (w : fixedVectors g J) :
    fixedTensorMap g J (a ⊗ₜ[k] w) = a • w.val := rfl

include hJ in
theorem fixedTensorMap_surjective (a : K) (ha : a ≠ 0) (hc : g a = -a) :
    Function.Surjective (fixedTensorMap g J) := by
  intro x
  let e := fixedPairEquiv g J hJ a ha hc
  let v := e x
  refine ⟨(1 : K) ⊗ₜ[k] v.1 + a ⊗ₜ[k] v.2, ?_⟩
  rw [map_add, fixedTensorMap_tmul, fixedTensorMap_tmul, one_smul]
  change e.symm (e x) = x
  exact e.symm_apply_apply x

section FiniteDimensional

variable [FiniteDimensional k K] [FiniteDimensional K V]

include hJ in
theorem finrank_fixedVectors (hK : finrank k K = 2) (a : K) (ha : a ≠ 0) (hc : g a = -a) :
    finrank k (fixedVectors g J) = finrank K V := by
  let : FiniteDimensional k V := FiniteDimensional.trans k K V
  have h := (fixedPairEquiv g J hJ a ha hc).finrank_eq
  rw [Module.finrank_prod, ← Module.finrank_mul_finrank k K V, hK] at h
  omega

/-- The scalar extension of the fixed space recovers the original standard. -/
def fixedTensorEquiv (hK : finrank k K = 2) (a : K) (ha : a ≠ 0) (hc : g a = -a) :
    (K ⊗[k] fixedVectors g J) ≃ₗ[K] V := by
  letI : FiniteDimensional k V := FiniteDimensional.trans k K V
  have hdim : finrank K (K ⊗[k] fixedVectors g J) = finrank K V := by
    rw [Module.finrank_baseChange, finrank_fixedVectors g J hJ hK a ha hc]
  have hs := fixedTensorMap_surjective g J hJ a ha hc
  exact LinearEquiv.ofBijective (fixedTensorMap g J)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hs, hs⟩

@[simp] theorem fixedTensorEquiv_tmul (hK : finrank k K = 2) (a : K) (ha : a ≠ 0)
    (hc : g a = -a) (b : K) (w : fixedVectors g J) :
    fixedTensorEquiv g J hJ hK a ha hc (b ⊗ₜ[k] w) = b • w.val := rfl

end FiniteDimensional

omit hJ in
theorem normalizedInvolution_of_norm (u : k) (a : K) (ha : a ≠ 0)
    (hn : a * g a = algebraMap k K u) (hSquare : ∀ v, J (J v) = algebraMap k K u • v) :
    Function.Involutive ((a⁻¹ : K) • J) := by
  intro v
  change a⁻¹ • J (a⁻¹ • J v) = v
  rw [map_smulₛₗ]
  change a⁻¹ • (g a⁻¹ • J (J v)) = v
  rw [map_inv₀, hSquare, smul_smul, smul_smul, ← hn]
  have hg : g a ≠ 0 := (map_ne_zero g).2 ha
  have he : a⁻¹ * (g a)⁻¹ * (a * g a) = 1 := by field_simp
  rw [he, one_smul]

omit hJ [CharZero k] in
theorem exists_antiInvariant (hg : g ≠ 1) (hgg : Function.Involutive g) :
    ∃ a : K, a ≠ 0 ∧ g a = -a := by
  have h : ∃ x, g x ≠ x := by
    by_contra! hh
    exact hg (AlgEquiv.ext hh)
  obtain ⟨x, hx⟩ := h
  refine ⟨g x - x, sub_ne_zero.mpr hx, ?_⟩
  rw [map_sub, hgg x, neg_sub]

#print axioms fixedPairEquiv
#print axioms fixedTensorMap_surjective
#print axioms fixedTensorEquiv
#print axioms normalizedInvolution_of_norm

end

end Mumford.QuadraticSemilinearDescent
