import MumfordUpstream.CubicHodgeReduction
import OAI.LinearAlgebra.Foundations.HodgeStructureOf
import Mathlib.Algebra.DirectSum.Module

/-! Purity and conjugation turn the vanishing of the third filtration
on the intrinsic odd intersection cohomology into type `(2,2)`. -/

namespace MumfordUpstream.CubicProjectiveTopology

open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

private theorem baseChange_commutes_conjugation (s : Module.End ℚ V) (x : ℂ ⊗[ℚ] V) :
    s.baseChange ℂ (conjugate _ x) = conjugate _ (s.baseChange ℂ x) := by
  refine TensorProduct.inductionOn x ?_ ?_
  · intro z v
    simp
  · intro x y hx hy
    simp only [map_add, hx, hy]

private theorem baseChange_involutive (s : Module.End ℚ V) (hs : Function.Involutive s) :
    Function.Involutive (s.baseChange ℂ) := by
  have h : s.comp s = LinearMap.id := LinearMap.ext hs
  have h' := congrArg (LinearMap.baseChange ℂ) h
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at h'
  exact LinearMap.congr_fun h'

private theorem odd_conjugation (s : Module.End ℚ V) {x : ℂ ⊗[ℚ] V}
    (hx : x ∈ (s.baseChange ℂ + LinearMap.id).ker) :
    conjugate _ x ∈ (s.baseChange ℂ + LinearMap.id).ker := by
  have h : s.baseChange ℂ x + x = 0 := LinearMap.mem_ker.mp hx
  apply LinearMap.mem_ker.mpr
  change s.baseChange ℂ (conjugate _ x) + conjugate _ x = 0
  rw [baseChange_commutes_conjugation, ← map_add, h, map_zero]

/-- On the actual degree-four intersection cohomology, the third filtration
vanishing implies that every odd rational class has type `(2,2)`. The pure
Hodge decomposition and the compatibility of the deck action with it are inputs. -/
theorem pureWeightFour_odd_le_middle_of_filtered_zero
    (s : Module.End ℚ V) (hs : Function.Involutive s)
    (H : Pure V 4) (F : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V))
    (hF : ∀ p q : ℕ, 3 ≤ p → H.piece p q ≤ F 3)
    (hDeck : ∀ (p q : ℕ) {x}, x ∈ H.piece p q → s.baseChange ℂ x ∈ H.piece p q)
    (hzero : F 3 ⊓ (s.baseChange ℂ + LinearMap.id).ker = ⊥) :
    (s.baseChange ℂ + LinearMap.id).ker ≤ H.piece 2 2 := by
  classical
  let S := s.baseChange ℂ
  let O := (S + LinearMap.id).ker
  let W : ℕ × ℕ → Submodule ℂ (ℂ ⊗[ℚ] V) := fun pq => H.piece pq.1 pq.2
  have hsum : (⨆ pq, W pq) = ⊤ := H.isInternal.submodule_iSup_eq_top
  let P : Module.End ℂ (ℂ ⊗[ℚ] V) := (1 / 2 : ℂ) • (LinearMap.id - S)
  have hP : P.range = O := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      have hsign : S (x - S x) = -(x - S x) := by
        rw [map_sub, baseChange_involutive s hs x, neg_sub]
      change S ((1 / 2 : ℂ) • (x - S x)) + (1 / 2 : ℂ) • (x - S x) = 0
      rw [map_smul, hsign, ← smul_add, neg_add_cancel, smul_zero]
    · intro x hx
      have hsign : S x = -x := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hx)
      refine ⟨x, ?_⟩
      change (1 / 2 : ℂ) • (x - S x) = x
      rw [hsign, sub_neg_eq_add, ← two_smul ℂ x, smul_smul]
      norm_num
  have hmap : P.range = ⨆ pq, (W pq).map P := by
    rw [← Submodule.map_iSup, hsum, Submodule.map_top]
  change O ≤ H.piece 2 2
  rw [← hP, hmap]
  apply iSup_le
  rintro ⟨p,q⟩ _ ⟨x, hx, rfl⟩
  have hxH : x ∈ H.piece p q := hx
  have hOdd : P x ∈ O := hP ▸ LinearMap.mem_range_self P x
  have hPure : P x ∈ H.piece p q :=
    (H.piece p q).smul_mem (1 / 2 : ℂ) ((H.piece p q).sub_mem hxH (hDeck p q hxH))
  have high {a b : ℕ} {y : ℂ ⊗[ℚ] V} (ha : 3 ≤ a) (hy : y ∈ H.piece a b) (ho : y ∈ O) : y = 0 := by
    have hm : y ∈ F 3 ⊓ (s.baseChange ℂ + LinearMap.id).ker := ⟨hF a b ha hy, ho⟩
    rw [hzero, Submodule.mem_bot] at hm
    exact hm
  by_cases hw : p + q = 4
  · by_cases hp : 3 ≤ p
    · rw [high hp hPure hOdd]
      exact (H.piece 2 2).zero_mem
    by_cases hq : 3 ≤ q
    · have hz := high hq ((H.conjugate_mem_iff q p (P x)).mpr hPure) (odd_conjugation s hOdd)
      have h := congrArg (conjugate V) hz
      rw [conjugate_conjugate, map_zero] at h
      rw [h]
      exact (H.piece 2 2).zero_mem
    have hp' : p = 2 := by omega
    have hq' : q = 2 := by omega
    simpa only [hp', hq'] using hPure
  · rw [H.piece_eq_bot_of_add_ne p q hw, Submodule.mem_bot] at hPure
    rw [hPure]
    exact (H.piece 2 2).zero_mem

/-- Every rational odd vector belongs to the rational middle Hodge subspace. -/
theorem pureWeightFour_odd_rational_hodge_of_filtered_zero
    (s : Module.End ℚ V) (hs : Function.Involutive s) (H : Pure V 4)
    (F : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V))
    (hF : ∀ p q : ℕ, 3 ≤ p → H.piece p q ≤ F 3)
    (hDeck : ∀ (p q : ℕ) {x}, x ∈ H.piece p q → s.baseChange ℂ x ∈ H.piece p q)
    (hzero : F 3 ⊓ (s.baseChange ℂ + LinearMap.id).ker = ⊥) (v : V)
    (hv : s v = -v) : v ∈ H.hodgeClasses 2 := by
  apply pureWeightFour_odd_le_middle_of_filtered_zero s hs H F hF hDeck hzero
  apply LinearMap.mem_ker.mpr
  change s.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] v) + (1 : ℂ) ⊗ₜ[ℚ] v = 0
  have h : s.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] v) = (1 : ℂ) ⊗ₜ[ℚ] s v := rfl
  rw [h, hv, TensorProduct.tmul_neg, neg_add_cancel]

/-- The weight-four conclusion for the actual witness intersection cohomology. -/
theorem compactWitnessOdd_rational_hodge_of_filtered_zero
    (H : Pure compactWitnessIH4 4) (F : ℤ → Submodule ℂ ComplexWitnessIH4)
    (hF : ∀ p q : ℕ, 3 ≤ p → H.piece p q ≤ F 3)
    (hDeck : ∀ (p q : ℕ) {x}, x ∈ H.piece p q → compactWitnessSignComplexIH4 x ∈ H.piece p q)
    (hzero : F 3 ⊓ compactWitnessOddIH4 = ⊥) (v : compactWitnessIH4)
    (hv : compactWitnessSignIH4 v = -v) : v ∈ H.hodgeClasses 2 :=
  pureWeightFour_odd_rational_hodge_of_filtered_zero compactWitnessSignIH4.toLinearMap
    compactWitnessSignIH4_involutive H F hF hDeck hzero v hv

#print axioms pureWeightFour_odd_le_middle_of_filtered_zero
#print axioms compactWitnessOdd_rational_hodge_of_filtered_zero

end

end MumfordUpstream.CubicProjectiveTopology
