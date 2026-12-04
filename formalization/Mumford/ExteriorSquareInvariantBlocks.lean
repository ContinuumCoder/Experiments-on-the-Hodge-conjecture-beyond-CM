import Mumford.PowerTensorCoordinates
import Mumford.SquareInvariantDivisors

/-! # Alternating invariant blocks in the exterior square -/

namespace Mumford.PowerTensorCoordinates

open Module Mumford.BalancedInvariants Mumford.ExteriorTensor Mumford.SquareInvariantDivisors Matrix
open scoped TensorProduct

noncomputable section

variable {K V ι : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [Fintype ι]

def exteriorTwoBlock (b : Basis (ι × FactorWord) K V) (w : ⋀[K]^2 V) (i j : ι) :
    SplitSquare K (Fin 3) (Fin 1) :=
  balancedCoordinates 1 b (alternatingSection K V 2 w) ![i, j]

private def exteriorTwoBlockEntry (b : Basis (ι × FactorWord) K V) (i j : ι)
    (x y : BalancedWord 1) : (⋀[K]^2 V) →ₗ[K] K where
  toFun w := exteriorTwoBlock b w i j x y
  map_add' w z := by simp only [exteriorTwoBlock, map_add, Pi.add_apply, Matrix.add_apply]
  map_smul' a w := by simp [exteriorTwoBlock, map_smul]

private theorem balancedTwo_tprod (b : Basis (ι × FactorWord) K V) (v : Fin 2 → V)
    (i j : ι) (x y : BalancedWord 1) :
    balancedCoordinates 1 b (PiTensorProduct.tprod K v) ![i, j] x y =
      b.repr (v 0) (i, fun l => x l 0) * b.repr (v 1) (j, fun l => y l 0) := by
  rw [balancedCoordinates_tprod, Fin.prod_univ_two]
  rfl

private theorem perms_two : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide

private theorem exteriorTwoBlock_decomposable (b : Basis (ι × FactorWord) K V)
    (v : Fin 2 → V) (i j : ι) (x y : BalancedWord 1) :
    exteriorTwoBlock b (exteriorPower.ιMulti K 2 v) i j x y =
      (2 : K)⁻¹ * (b.repr (v 0) (i, fun l => x l 0) * b.repr (v 1) (j, fun l => y l 0) -
        b.repr (v 1) (i, fun l => x l 0) * b.repr (v 0) (j, fun l => y l 0)) := by
  rw [exteriorTwoBlock, alternatingSection, LinearMap.smul_apply, exteriorPower.toTensorPower_apply_ιMulti,
    perms_two, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), balancedTwo_tprod, sub_eq_add_neg] <;> ring

theorem exteriorTwoBlock_skew (b : Basis (ι × FactorWord) K V) (w : ⋀[K]^2 V) (i j : ι) :
    exteriorTwoBlock b w i j = -(exteriorTwoBlock b w j i).transpose := by
  ext x y
  have h : exteriorTwoBlockEntry b i j x y = -(exteriorTwoBlockEntry b j i y x) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change exteriorTwoBlock b (exteriorPower.ιMulti K 2 v) i j x y =
      -(exteriorTwoBlock b (exteriorPower.ιMulti K 2 v) j i y x)
    rw [exteriorTwoBlock_decomposable, exteriorTwoBlock_decomposable]
    ring
  exact LinearMap.congr_fun h w

/-- The diagonal split action leaves three possible alternating blocks in
degree two on the square, corresponding to the two diagonal and the mixed polarization. -/
theorem fixed_exterior_two_on_square (b : Basis (Fin 2 × FactorWord) K V) (w : ⋀[K]^2 V)
    (hfixed : ∀ M : Fin 3 → Matrix (Fin 2) (Fin 2) K, (∀ l, (M l).det = 1) →
      exteriorPower.map 2 (factorwiseAction b M) w = w) :
    ∃ a c d : K, exteriorTwoBlock b w 0 0 = a • gramMatrix ∧ exteriorTwoBlock b w 0 1 = c • gramMatrix ∧
      exteriorTwoBlock b w 1 0 = c • gramMatrix ∧ exteriorTwoBlock b w 1 1 = d • gramMatrix := by
  apply square_invariant_alternating_blocks K (exteriorTwoBlock b w) (exteriorTwoBlock_skew b w)
  intro i j M hM
  apply balancedCoordinates_fixed
  · intro N hN
    rw [← alternatingSection_natural, hfixed N hN]
  · exact hM

theorem exteriorTwoBlock_injective (b : Basis (ι × FactorWord) K V) {w z : ⋀[K]^2 V}
    (h : ∀ i j, exteriorTwoBlock b w i j = exteriorTwoBlock b z i j) : w = z := by
  have ha : alternatingSection K V 2 w = alternatingSection K V 2 z := by
    apply (balancedCoordinates 1 b).injective
    funext a
    have he : a = ![a 0, a 1] := by funext j; fin_cases j <;> rfl
    rw [he]
    exact h (a 0) (a 1)
  simpa only [wedge_alternatingSection] using congrArg (wedge K V 2) ha

/-- Read one entry of each of the three independent alternating blocks. -/
def exteriorTwoSignature (b : Basis (Fin 2 × FactorWord) K V) : (⋀[K]^2 V) →ₗ[K] (Fin 3 → K) :=
  LinearMap.pi ![exteriorTwoBlockEntry b 0 0 0 (fun _ _ => 1),
    exteriorTwoBlockEntry b 0 1 0 (fun _ _ => 1), exteriorTwoBlockEntry b 1 1 0 (fun _ _ => 1)]

/-- These three entries detect zero on the fixed subspace, regardless of
the choice of a basis for the polarization classes. -/
theorem exteriorTwoSignature_eq_zero_of_fixed (b : Basis (Fin 2 × FactorWord) K V) (w : ⋀[K]^2 V)
    (hfixed : ∀ M : Fin 3 → Matrix (Fin 2) (Fin 2) K, (∀ l, (M l).det = 1) →
      exteriorPower.map 2 (factorwiseAction b M) w = w)
    (h : exteriorTwoSignature b w = 0) : w = 0 := by
  obtain ⟨a, c, d, h₀, h₁, h₁', h₂⟩ := fixed_exterior_two_on_square b w hfixed
  have hGram : (gramMatrix : SplitSquare K (Fin 3) (Fin 1)) 0 (fun _ _ => 1) = 1 := by
    change (∏ _ : Fin 3, ∏ _ : Fin 1, omegaMatrix (k := K) 0 1) = 1
    simp [omegaMatrix]
  have ha : a = 0 := by
    have h' := congrFun h 0
    change exteriorTwoBlock b w 0 0 0 (fun _ _ => 1) = 0 at h'
    simpa only [h₀, Matrix.smul_apply, smul_eq_mul, hGram, mul_one] using h'
  have hc : c = 0 := by
    have h' := congrFun h 1
    change exteriorTwoBlock b w 0 1 0 (fun _ _ => 1) = 0 at h'
    simpa only [h₁, Matrix.smul_apply, smul_eq_mul, hGram, mul_one] using h'
  have hd : d = 0 := by
    have h' := congrFun h 2
    change exteriorTwoBlock b w 1 1 0 (fun _ _ => 1) = 0 at h'
    simpa only [h₂, Matrix.smul_apply, smul_eq_mul, hGram, mul_one] using h'
  apply exteriorTwoBlock_injective b
  intro i j
  have hzero : exteriorTwoBlock b 0 i j = 0 := by simp [exteriorTwoBlock]
  rw [hzero]
  fin_cases i <;> fin_cases j
  · change exteriorTwoBlock b w 0 0 = 0
    rw [h₀, ha, zero_smul]
  · change exteriorTwoBlock b w 0 1 = 0
    rw [h₁, hc, zero_smul]
  · change exteriorTwoBlock b w 1 0 = 0
    rw [h₁', hc, zero_smul]
  · change exteriorTwoBlock b w 1 1 = 0
    rw [h₂, hd, zero_smul]

/-- If the two polarization pullbacks and the mixed polarization have
their three nonzero Gram blocks, they span the invariant exterior square. -/
theorem fixed_exterior_two_mem_span_polarizations (b : Basis (Fin 2 × FactorWord) K V)
    (w p₀ p₁ p₂ : ⋀[K]^2 V)
    (hfixed : ∀ M : Fin 3 → Matrix (Fin 2) (Fin 2) K, (∀ l, (M l).det = 1) →
      exteriorPower.map 2 (factorwiseAction b M) w = w)
    (s₀ s₁ s₂ : K) (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (h₀ : ∀ i j, exteriorTwoBlock b p₀ i j = if i = 0 ∧ j = 0 then s₀ • gramMatrix else 0)
    (h₁ : ∀ i j, exteriorTwoBlock b p₁ i j = if i ≠ j then s₁ • gramMatrix else 0)
    (h₂ : ∀ i j, exteriorTwoBlock b p₂ i j = if i = 1 ∧ j = 1 then s₂ • gramMatrix else 0) :
    w ∈ Submodule.span K {p₀, p₁, p₂} := by
  obtain ⟨a, c, d, hw₀, hw₁, hw₁', hw₂⟩ := fixed_exterior_two_on_square b w hfixed
  have hcomb : w = (a / s₀) • p₀ + (c / s₁) • p₁ + (d / s₂) • p₂ := by
    apply exteriorTwoBlock_injective b
    intro i j
    have hx : exteriorTwoBlock b ((a / s₀) • p₀ + (c / s₁) • p₁ + (d / s₂) • p₂) i j =
        (a / s₀) • exteriorTwoBlock b p₀ i j + (c / s₁) • exteriorTwoBlock b p₁ i j +
          (d / s₂) • exteriorTwoBlock b p₂ i j := by
      simp [exteriorTwoBlock, map_add, map_smul]
    rw [hx, h₀, h₁, h₂]
    fin_cases i <;> fin_cases j <;>
      simp [hw₀, hw₁, hw₁', hw₂, smul_smul, div_mul_cancel₀, hs₀, hs₁, hs₂]
  rw [hcomb]
  apply Submodule.add_mem
  · apply Submodule.add_mem
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

#print axioms exteriorTwoBlock_skew
#print axioms fixed_exterior_two_on_square
#print axioms exteriorTwoSignature_eq_zero_of_fixed
#print axioms fixed_exterior_two_mem_span_polarizations

end

end Mumford.PowerTensorCoordinates
