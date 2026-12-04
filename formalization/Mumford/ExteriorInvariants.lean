import Mumford.BalancedInvariants
import Mumford.ExceptionalComparison

/-!
# The exterior-square commutant in the Mumford tensor model

The double-slot permutation acts on the full tensor square. Compression to
its negative eigenspace identifies the eight independent slot permutations
in opposite pairs. Four representatives suffice on the exterior square.
-/

namespace Mumford.ExteriorInvariants

open Mumford.SlotInvariants Mumford.BalancedInvariants

abbrev FourfoldWord := SplitWord (Fin 3) (Fin 2)
abbrev FourfoldMatrix (K : Type*) := Matrix FourfoldWord FourfoldWord K
abbrev TwoSlotPerm := Equiv.Perm (Fin 2)

private def transposition : TwoSlotPerm := Equiv.swap 0 1

private theorem transposition_sq : transposition * transposition = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> decide

theorem perm_eq_one_or_swap (σ : TwoSlotPerm) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have hzero : ∀ i : Fin 2, i = 0 ∨ i = 1 := by intro i; fin_cases i <;> simp
  rcases hzero (σ 0) with h | h
  · left
    apply Equiv.ext
    intro i
    have h₁ : σ 1 = 1 := (hzero (σ 1)).resolve_left (fun h₁ =>
      (by decide : (1 : Fin 2) ≠ 0) (σ.injective (h₁.trans h.symm)))
    fin_cases i <;> assumption
  · right
    apply Equiv.ext
    intro i
    have h₁ : σ 1 = 0 := (hzero (σ 1)).resolve_right (fun h₁ =>
      (by decide : (1 : Fin 2) ≠ 0) (σ.injective (h₁.trans h.symm)))
    fin_cases i <;> simpa using (by assumption : _)

/-- Swap the two slots at every label simultaneously. -/
def globalSwap : SlotPerm (Fin 3) (Fin 2) := fun _ => transposition

private theorem globalSwap_sq : globalSwap * globalSwap = 1 := by
  funext i
  exact transposition_sq

variable {K : Type*} [Field K] [CharZero K]

/-- The antisymmetrizer on the tensor square in the word basis. -/
def exteriorProjector : FourfoldMatrix K :=
  (1 / 2 : K) • (1 - permutationMatrix globalSwap)

private theorem exterior_mul_globalSwap :
    (exteriorProjector : FourfoldMatrix K) * permutationMatrix globalSwap = -exteriorProjector := by
  let P : SlotPerm (Fin 3) (Fin 2) →* FourfoldMatrix K := permutationMatrixHom
  change ((1 / 2 : K) • (1 - P globalSwap)) * P globalSwap = -((1 / 2 : K) • (1 - P globalSwap))
  rw [Matrix.smul_mul, sub_mul, one_mul, ← map_mul, globalSwap_sq, map_one]
  ext a b
  simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private def representative (p : TwoSlotPerm × TwoSlotPerm) : SlotPerm (Fin 3) (Fin 2) :=
  ![1, p.1, p.2]

private theorem eq_representative (σ : SlotPerm (Fin 3) (Fin 2)) (h : σ 0 = 1) :
    σ = representative (σ 1, σ 2) := by
  funext i
  fin_cases i
  · exact h
  · rfl
  · rfl

private def compressedRepresentative (p : TwoSlotPerm × TwoSlotPerm) : FourfoldMatrix K :=
  exteriorProjector * permutationMatrix (representative p)

private theorem exterior_mul_permutation_mem (σ : SlotPerm (Fin 3) (Fin 2)) :
    (exteriorProjector : FourfoldMatrix K) * permutationMatrix σ ∈
      Submodule.span K (Set.range compressedRepresentative) := by
  rcases perm_eq_one_or_swap (σ 0) with h | h
  · rw [eq_representative σ h]
    exact Submodule.subset_span ⟨_, rfl⟩
  · let P : SlotPerm (Fin 3) (Fin 2) →* FourfoldMatrix K := permutationMatrixHom
    have hrep : (globalSwap * σ) 0 = 1 := by
      change transposition * σ 0 = 1
      rw [h]
      exact transposition_sq
    have hmem : (exteriorProjector : FourfoldMatrix K) * P (globalSwap * σ) ∈
        Submodule.span K (Set.range compressedRepresentative) := by
      rw [eq_representative (globalSwap * σ) hrep]
      exact Submodule.subset_span ⟨_, rfl⟩
    have hcompress : (exteriorProjector : FourfoldMatrix K) * P (globalSwap * σ) =
        -(exteriorProjector * P σ) := by
      rw [map_mul, ← mul_assoc]
      change ((exteriorProjector : FourfoldMatrix K) * permutationMatrix globalSwap) * P σ = _
      rw [exterior_mul_globalSwap, neg_mul]
    rw [hcompress] at hmem
    exact neg_mem_iff.mp hmem

private theorem exterior_mul_span_mem (T : FourfoldMatrix K)
    (hT : T ∈ Submodule.span K (Set.range (permutationMatrix (R := K)
      (L := Fin 3) (I := Fin 2) (D := Fin 2)))) :
    exteriorProjector * T ∈ Submodule.span K (Set.range compressedRepresentative) := by
  induction hT using Submodule.span_induction with
  | mem X hX => obtain ⟨σ, rfl⟩ := hX; exact exterior_mul_permutation_mem σ
  | zero => simp
  | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul c _ _ h => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c h

/-- Any subspace transported faithfully to the simultaneous commutant and
supported on the exterior square has dimension at most four. The geometric
Hodge comparison supplies the intertwining and support hypotheses. -/
theorem finrank_le_four_of_split_exterior_comparison {H : Type*} [AddCommGroup H] [Module K H]
    (compare : H →ₗ[K] FourfoldMatrix K) (hcompare : Function.Injective compare)
    (hcommute : ∀ (x : H) (M : Fin 3 → Matrix (Fin 2) (Fin 2) K),
      (∀ l, (M l).det = 1) → Commute (compare x) (tensorPower (I := Fin 2) M))
    (hsupport : ∀ x, exteriorProjector * compare x = compare x) :
    Module.finrank K H ≤ 4 := by
  let U : Submodule K (FourfoldMatrix K) := Submodule.span K (Set.range compressedRepresentative)
  let f : H →ₗ[K] U := compare.codRestrict U fun x => by
    rw [← hsupport x]
    exact exterior_mul_span_mem _ (mem_span_permutationMatrix_of_commute_SL2 _ (hcommute x))
  have hf : Function.Injective f := fun x y h => hcompare (congrArg Subtype.val h)
  refine (LinearMap.finrank_le_finrank_of_injective hf).trans ?_
  have hbound := finrank_range_le_card (R := K) (compressedRepresentative (K := K))
  simpa [U, Set.finrank, Fintype.card_prod, Fintype.card_perm, TwoSlotPerm] using hbound

/-- The upper bound from the exterior-square commutant and two independent
classes in the divisor quotient give the exact dimension, once the two
independent divisor products have been identified. -/
theorem finrank_quotient_eq_two_of_split_exterior_comparison {H : Type*}
    [AddCommGroup H] [Module K H]
    (compare : H →ₗ[K] FourfoldMatrix K) (hcompare : Function.Injective compare)
    (hcommute : ∀ (x : H) (M : Fin 3 → Matrix (Fin 2) (Fin 2) K),
      (∀ l, (M l).det = 1) → Commute (compare x) (tensorPower (I := Fin 2) M))
    (hsupport : ∀ x, exteriorProjector * compare x = compare x)
    (divisors : Submodule K H) (hdivisors : 2 ≤ Module.finrank K divisors)
    (classes : Fin 2 → H ⧸ divisors) (hclasses : LinearIndependent K classes) :
    Module.finrank K (H ⧸ divisors) = 2 := by
  have : FiniteDimensional K H := FiniteDimensional.of_injective compare hcompare
  have upper := finrank_le_four_of_split_exterior_comparison compare hcompare hcommute hsupport
  have lower : 2 ≤ Module.finrank K (H ⧸ divisors) := by
    simpa only [Fintype.card_fin] using hclasses.fintype_card_le_finrank
  have rankSum := divisors.finrank_quotient_add_finrank
  omega

/-- After the split Hodge comparison and the two geometric divisor
comparisons are supplied, the exceptional quotient has dimension two.
Its independent classes are given by the weights of `μ` and `μ²`. -/
theorem finrank_cubic_exceptional_quotient_of_comparison [Algebra ℚ K]
    {F H : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    [AddCommGroup H] [Module K H]
    (hdeg : Module.finrank ℚ F = 3) (σ : Fin 3 → F →ₐ[ℚ] K) (hσ : Function.Injective σ)
    (μ : F) (hμ : μ ∉ Set.range (algebraMap ℚ F))
    (split : H →ₗ[K] FourfoldMatrix K) (hsplit : Function.Injective split)
    (hcommute : ∀ (x : H) (M : Fin 3 → Matrix (Fin 2) (Fin 2) K),
      (∀ l, (M l).det = 1) → Commute (split x) (tensorPower (I := Fin 2) M))
    (hsupport : ∀ x, exteriorProjector * split x = split x)
    (compare : ExceptionalComparison.projectorSpan K →ₗ[K] H)
    (hcompare : Function.Injective compare)
    (divisors : Submodule K H)
    (hdiv : divisors = Submodule.span K
      {compare ExceptionalComparison.trivialBlock, compare ExceptionalComparison.exteriorBlock}) :
    Module.finrank K (H ⧸ divisors) = 2 := by
  have hdivisor := ExceptionalComparison.finrank_divisor_products_of_exact_span compare hcompare divisors hdiv
  have hclasses := ExceptionalComparison.cubic_weight_classes_linearlyIndependent_in_quotient
    hdeg σ hσ μ hμ compare hcompare divisors hdiv.le
  exact finrank_quotient_eq_two_of_split_exterior_comparison split hsplit hcommute hsupport
    divisors hdivisor.ge _ hclasses

end Mumford.ExteriorInvariants
