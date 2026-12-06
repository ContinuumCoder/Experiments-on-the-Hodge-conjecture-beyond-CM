import MumfordUpstream.CurveProductMiddlePairing
import MumfordUpstream.NativeMarkedCubeSpan
import MumfordUpstream.ComplexSpanningInvariance

/-! # A finite pairing criterion for the pulled-back normalized exterior cube -/

namespace Mumford.Betti

open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {I : Type*} [Fintype I] [DecidableEq I]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A nonzero diagonal of Betti pairings certifies all the proposed
geometric words at once. -/
theorem linearIndependent_of_dual_word_pairs
    (Q : LinearMap.BilinForm ℂ V) (a b : I → V) (d : I → ℂ)
    (hd : ∀ i, d i ≠ 0)
    (hQ : ∀ i j, Q (b i) (a j) = if i = j then d i else 0) :
    LinearIndependent ℂ a := by
  classical
  rw [linearIndependent_iff_injective_fintypeLinearCombination, ← LinearMap.ker_eq_bot,
    Submodule.eq_bot_iff]
  intro c hc
  change Fintype.linearCombination ℂ a c = 0 at hc
  funext i
  have he := congrArg (Q (b i)) hc
  rw [Fintype.linearCombination_apply,map_sum,map_zero] at he
  simp only [map_smul,hQ,smul_eq_mul] at he
  rw [Finset.sum_eq_single i] at he
  · rw [if_pos rfl] at he
    exact (mul_eq_zero.mp he).resolve_right (hd i)
  · intro j _ hji
    rw [if_neg (Ne.symm hji),mul_zero]
  · simp

/-- The middle pairing on a finite span has zero right radical when
each spanning class pairs to a nonzero value with its own test class
and to zero with the other test classes. -/
theorem rightRadical_eq_zero_of_dual_word_pairs
    (Q : LinearMap.BilinForm ℂ V) (a b : I → V) (d : I → ℂ)
    (hb : ∀ i, b i ∈ Submodule.span ℂ (Set.range a))
    (hd : ∀ i, d i ≠ 0)
    (hQ : ∀ i j, Q (b i) (a j) = if i = j then d i else 0)
    (x : V) (hx : x ∈ Submodule.span ℂ (Set.range a))
    (h : ∀ y ∈ Submodule.span ℂ (Set.range a), Q y x = 0) : x = 0 := by
  classical
  obtain ⟨c,hc⟩ := show x ∈ (Fintype.linearCombination ℂ a).range by
    rw [Fintype.range_linearCombination]
    exact hx
  have hre : x = ∑ i, c i • a i :=
    hc.symm.trans (Fintype.linearCombination_apply ℂ a c)
  have hz (i : I) : c i = 0 := by
    have e := h (b i) (hb i)
    rw [hre,map_sum] at e
    simp only [map_smul,hQ,smul_eq_mul] at e
    rw [Finset.sum_eq_single i] at e
    · rw [if_pos rfl] at e
      exact (mul_eq_zero.mp e).resolve_right (hd i)
    · intro j _ hji
      rw [if_neg hji.symm,mul_zero]
    · simp
  simpa only [hz,zero_smul,Finset.sum_const_zero] using hre

/-- Only matched permutations contribute when pairing two signed
averages. The two signs multiply to one. -/
theorem pairing_of_signed_exterior_averages {P : Type*} [Fintype P] [DecidableEq P] [Nonempty P]
    (Q : LinearMap.BilinForm ℂ V) (a b : I → P → V) (d : I → ℂ) (s : P → ℂ)
    (hs : ∀ p, s p * s p = 1)
    (hQ : ∀ i j p q, Q (b i p) (a j q) = if i = j ∧ p = q then d i else 0)
    (i j : I) :
    let k := (Fintype.card P : ℂ)
    Q (k⁻¹ • ∑ p, s p • b i p) (k⁻¹ • ∑ p, s p • a j p) =
      if i = j then k⁻¹ * d i else 0 := by
  classical
  let k := (Fintype.card P : ℂ)
  have hk : k ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he : Q (∑ p, s p • b i p) (∑ q, s q • a j q) =
      ∑ p, ∑ q, (s p * s q) * (if i = j ∧ p = q then d i else 0) := by
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hQ, Finset.mul_sum, mul_assoc, @eq_comm P]
  have hp (p : P) : (∑ q, (s p * s q) * (if i = j ∧ p = q then d i else 0)) =
      if i = j then d i else 0 := by
    rw [Finset.sum_eq_single p]
    · simp [hs p]
    · intro q _ hq
      simp [hq.symm]
    · simp
  have hSum := he.trans (Finset.sum_congr rfl (fun p _ => hp p))
  change Q (k⁻¹ • ∑ p, s p • b i p) (k⁻¹ • ∑ p, s p • a j p) = _
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hSum, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ]
  by_cases h : i = j
  · simp only [h, if_true]
    change k⁻¹ * (k⁻¹ * (k * d j)) = k⁻¹ * d j
    rw [← mul_assoc k⁻¹ k, inv_mul_cancel₀ hk, one_mul]
  · simp [h]

variable {U W : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup W] [Module ℚ W]

/-- In the curve-product application take (a) to be the sixteen
projected words and (b) the words with the opposite orientation.
The finite complex pairing calculation then detects the rational cup
radical on the actual image of the five-factor pullback. -/
theorem rational_middle_nondegenerate_of_dual_word_pairs
    (Q : LinearMap.BilinForm ℚ W) (r : U →ₗ[ℚ] W) (hr : Function.Injective r)
    (a b : I → Complexification W) (d : I → ℂ)
    (hspan : (r.baseChange ℂ).range = Submodule.span ℂ (Set.range a))
    (hb : ∀ i, b i ∈ Submodule.span ℂ (Set.range a))
    (hd : ∀ i, d i ≠ 0)
    (hQ : ∀ i j, Q.baseChange ℂ (b i) (a j) = if i = j then d i else 0)
    (x : U) (h : ∀ y, Q (r y) (r x) = 0) : x = 0 := by
  let w : Complexification W := (1 : ℂ) ⊗ₜ[ℚ] r x
  have hw : w ∈ Submodule.span ℂ (Set.range a) := by
    rw [← hspan]
    exact ⟨(1 : ℂ) ⊗ₜ[ℚ] x,rfl⟩
  have hz (t : Complexification U) : Q.baseChange ℂ (r.baseChange ℂ t) w = 0 := by
    induction t using TensorProduct.inductionOn with
    | tmul c y => simp [w,LinearMap.BilinForm.baseChange_tmul,h y]
    | add y z hy hz => rw [map_add,map_add,LinearMap.add_apply,hy,hz,add_zero]
  have hwz := rightRadical_eq_zero_of_dual_word_pairs (Q.baseChange ℂ) a b d hb hd hQ w hw
    (fun y hy => by
      rw [← hspan] at hy
      obtain ⟨t,rfl⟩ := hy
      exact hz t)
  have hx := (MumfordUpstream.ComplexSpanningInvariance.one_tmul_eq_zero_iff (r x)).mp hwz
  exact hr (hx.trans (map_zero r).symm)

#print axioms rational_middle_nondegenerate_of_dual_word_pairs
#print axioms pairing_of_signed_exterior_averages
#print axioms linearIndependent_of_dual_word_pairs

end

end Mumford.Betti
