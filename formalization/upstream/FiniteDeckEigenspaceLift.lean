import Mathlib

/-! Lifting a primitive character through a surjective linear comparison. -/

namespace MumfordUpstream.FiniteDeckEigenspaceLift

open scoped BigOperators

noncomputable section

variable {K U V : Type*} [Field K] [CharZero K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- A fixed vector in the image of an equivariant map lifts to a fixed
vector when the action on the source has finite order. -/
theorem exists_lift_fixed (L : U →ₗ[K] V) (T : Module.End K U) (S : Module.End K V)
    (d : ℕ) (hd : d ≠ 0) (hT : T ^ d = 1) (hNat : L.comp T = S.comp L)
    {y : V} (hImage : y ∈ L.range) (hy : S y = y) :
    ∃ x : U, T x = x ∧ L x = y := by
  obtain ⟨x,hx⟩ := hImage
  let p (j : ℕ) := (T ^ j) x
  have hpd : p d = p 0 := by simp [p, hT]
  have hSum : (∑ j ∈ Finset.range d, p (j + 1)) = ∑ j ∈ Finset.range d, p j := by
    have he := (Finset.sum_range_succ' p d).symm.trans (Finset.sum_range_succ p d)
    rw [hpd] at he
    exact add_right_cancel he
  have hNat' : ∀ a : U, L (T a) = S (L a) := fun a => LinearMap.congr_fun hNat a
  have hp : ∀ j : ℕ, L (p j) = y := by
    intro j
    induction j with
    | zero => simpa only [p, pow_zero, Module.End.one_apply] using hx
    | succ j ih =>
      change L ((T ^ (j + 1)) x) = y
      rw [pow_succ', Module.End.mul_apply]
      exact (hNat' _).trans (by rw [show L ((T^j) x) = y from ih, hy])
  let z := (d : K)⁻¹ • ∑ j ∈ Finset.range d, p j
  refine ⟨z,?_,?_⟩
  · unfold z
    rw [map_smul, map_sum]
    have he (j : ℕ) : T (p j) = p (j+1) := by
      simp only [p, pow_succ', Module.End.mul_apply]
    simp only [he, hSum]
  · unfold z
    rw [map_smul, map_sum]
    simp only [hp, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hd : (d : K) ≠ 0)]

/-- A character vector in an equivariant image has a lift of the same
character on a source with finite-order action. -/
theorem exists_lift_eigen (L : U →ₗ[K] V) (T : Module.End K U) (S : Module.End K V)
    (d : ℕ) (hd : d ≠ 0) (hT : T ^ d = 1) (hNat : L.comp T = S.comp L)
    (c : K) (hc : c ^ d = 1) {y : V} (hImage : y ∈ L.range) (hy : S y = c • y) :
    ∃ x : U, T x = c • x ∧ L x = y := by
  have hc₀ : c ≠ 0 := by
    intro h
    rw [h, zero_pow hd] at hc
    exact zero_ne_one hc
  have hT' : (c⁻¹ • T) ^ d = 1 := by
    rw [smul_pow, inv_pow, hc, hT, inv_one, one_smul]
  have hNat' : L.comp (c⁻¹ • T) = (c⁻¹ • S).comp L := by
    ext u
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul] using
      congrArg (c⁻¹ • ·) (LinearMap.congr_fun hNat u)
  have hy' : (c⁻¹ • S) y = y := by
    rw [LinearMap.smul_apply, hy, inv_smul_smul₀ hc₀]
  obtain ⟨x,hx,hL⟩ := exists_lift_fixed L (c⁻¹ • T) (c⁻¹ • S) d hd hT' hNat' hImage hy'
  refine ⟨x,?_,hL⟩
  have he := congrArg (c • ·) hx
  simpa only [LinearMap.smul_apply, smul_inv_smul₀ hc₀] using he

#print axioms exists_lift_eigen

end

end MumfordUpstream.FiniteDeckEigenspaceLift
