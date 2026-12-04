import Mumford.PolarizationRankOne

/-! The divisor pairings and the exceptional projectors use the same
exterior tensor coordinates after contraction with the product form. -/

namespace Mumford.ExteriorInvariants

open Matrix Mumford.Contractions Mumford.BalancedInvariants Mumford.SlotInvariants

noncomputable section

variable {K : Type*} [Field K] [Algebra ℚ K] [CharZero K]

/-- Put split projectors into the word order of the exterior cup tables. -/
def reindexExterior (P : Matrix TripleIndex TripleIndex K) : FourfoldMatrix K :=
  fun x y => P (exteriorWordIndex x) (exteriorWordIndex y)

/-- The change from the contraction order to the cup-table order is linear. -/
def reindexExteriorLinear : Matrix TripleIndex TripleIndex K →ₗ[K] FourfoldMatrix K :=
  (Matrix.reindexAlgEquiv K K exteriorWordIndex.symm).toLinearMap

@[simp] theorem reindexExteriorLinear_apply (P : Matrix TripleIndex TripleIndex K) :
    reindexExteriorLinear P = reindexExterior P := rfl

private theorem reindexExterior_mul (P Q : Matrix TripleIndex TripleIndex K) :
    reindexExterior (P * Q) = reindexExterior P * reindexExterior Q :=
  (Matrix.reindexAlgEquiv K K exteriorWordIndex.symm).map_mul P Q

private def swapPair (x : PairIndex) : PairIndex := (x.2, x.1)

private def swapTriple (x : TripleIndex) : TripleIndex := ((swapPair x.1.1, swapPair x.1.2), swapPair x.2)

private theorem exteriorProjection_entries (x y : TripleIndex) :
    exteriorProjection x y = (1 / 2 : ℚ) * ((if x = y then 1 else 0) - (if x = swapTriple y then 1 else 0)) := by
  have h : ((if x.1.1 = swapPair y.1.1 then (1 : ℚ) else 0) *
      (if x.1.2 = swapPair y.1.2 then 1 else 0)) * (if x.2 = swapPair y.2 then 1 else 0) =
        if x = swapTriple y then 1 else 0 := by
    rcases x with ⟨⟨x₀, x₁⟩, x₂⟩
    rcases y with ⟨⟨y₀, y₁⟩, y₂⟩
    simp only [swapTriple, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [exteriorProjection, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply]
  change (1 / 2 : ℚ) * ((if x = y then 1 else 0) -
    ((if x.1.1 = swapPair y.1.1 then 1 else 0) * (if x.1.2 = swapPair y.1.2 then 1 else 0)) *
      (if x.2 = swapPair y.2 then 1 else 0)) = _
  rw [h]

private theorem exteriorWordIndex_swap (x : FourfoldWord) :
    exteriorWordIndex (permuteWords globalSwap x) = swapTriple (exteriorWordIndex x) := rfl

private theorem permuteWords_globalSwap_involutive : Function.Involutive (permuteWords globalSwap : FourfoldWord → FourfoldWord) := by
  intro x
  funext l i
  fin_cases i <;> rfl

/-- The scalar-extended alternating projector in the contraction basis
is exactly the exterior projector in the cup-table basis. -/
theorem reindexExterior_exteriorProjection :
    reindexExterior (extendCoefficients (K := K) exteriorProjection) = exteriorProjector := by
  ext x y
  have hxy : exteriorWordIndex x = exteriorWordIndex y ↔ x = y := exteriorWordIndex.injective.eq_iff
  have hswap : exteriorWordIndex x = swapTriple (exteriorWordIndex y) ↔ permuteWords globalSwap x = y := by
    rw [← exteriorWordIndex_swap, exteriorWordIndex.injective.eq_iff]
    constructor
    · rintro rfl
      exact permuteWords_globalSwap_involutive _
    · intro h
      rw [← h, permuteWords_globalSwap_involutive]
  have hperm : (permutationMatrix globalSwap : FourfoldMatrix K) x y =
      if permuteWords globalSwap x = y then 1 else 0 := by
    simp [permutationMatrix, eq_comm]
  unfold reindexExterior extendCoefficients exteriorProjector
  simp only [Matrix.map_apply, exteriorProjection_entries, hxy, hswap, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply, Matrix.one_apply, hperm, map_mul, map_sub, map_div₀,
    map_one, map_ofNat]
  split_ifs <;> simp_all

private theorem reindexExterior_preserves_exterior_support (P : TripleMatrix)
    (hleft : exteriorProjection * P = P) (hright : P * exteriorProjection = P) :
    exteriorProjector * reindexExterior (extendCoefficients (K := K) P) =
        reindexExterior (extendCoefficients P) ∧
      reindexExterior (extendCoefficients (K := K) P) * exteriorProjector =
        reindexExterior (extendCoefficients P) := by
  have hm (A B : TripleMatrix) : extendCoefficients (K := K) (A * B) =
      extendCoefficients A * extendCoefficients B := Matrix.map_mul
  have hl := congrArg (fun Q => reindexExterior (extendCoefficients (K := K) Q)) hleft
  have hr := congrArg (fun Q => reindexExterior (extendCoefficients (K := K) Q)) hright
  rw [hm, reindexExterior_mul, reindexExterior_exteriorProjection] at hl hr
  exact ⟨hl, hr⟩

/-- Every projector in the four-block space is supported in the
exterior square on both axes of the split matrix. -/
theorem reindexExterior_projectorSpan_supported
    (m : Mumford.ExceptionalComparison.projectorSpan K) :
    exteriorProjector * reindexExterior m.val = reindexExterior m.val ∧
      reindexExterior m.val * exteriorProjector = reindexExterior m.val := by
  let E : FourfoldMatrix K := exteriorProjector
  let L := (LinearMap.mulLeft K E).comp reindexExteriorLinear - reindexExteriorLinear
  let R := (LinearMap.mulRight K E).comp reindexExteriorLinear - reindexExteriorLinear
  let S := L.ker ⊓ R.ker
  have hS (x : Matrix TripleIndex TripleIndex K) : x ∈ S ↔
      E * reindexExterior x = reindexExterior x ∧ reindexExterior x * E = reindexExterior x := by
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]
    change (E * reindexExterior x - reindexExterior x = 0 ∧
      reindexExterior x * E - reindexExterior x = 0) ↔ _
    simp only [sub_eq_zero]
  apply (hS m.val).1
  have hle : Mumford.ExceptionalComparison.projectorSpan K ≤ S := by
    apply Submodule.span_le.mpr
    intro x hx
    apply (hS x).2
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact reindexExterior_preserves_exterior_support trivialProjector
        trivialProjector_exterior_supported.1 trivialProjector_exterior_supported.2
    · obtain ⟨i, rfl⟩ := hx
      exact reindexExterior_preserves_exterior_support (exceptionalProjector i)
        (exceptionalProjector_exterior_supported i).1 (exceptionalProjector_exterior_supported i).2
  exact hle m.property

omit [CharZero K] in
@[simp] theorem reindexExterior_trivialProjector :
    reindexExterior (extendCoefficients (K := K) trivialProjector) = trivialExteriorProjector := rfl

omit [Algebra ℚ K] [CharZero K] in
theorem gramMatrix_fourfold_sq : (gramMatrix : FourfoldMatrix K) * gramMatrix = 1 := by
  have hΩ : (omegaMatrix (k := K)) * omegaMatrix = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [omegaMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  rw [gramMatrix, ← tensorPower_mul]
  simp_rw [hΩ]
  have h : tensorPower (I := Fin 2) (fun _ : Fin 3 => (-1 : Matrix (Fin 2) (Fin 2) K)) =
      tensorPower (I := Fin 2) (fun _ : Fin 3 => (1 : Matrix (Fin 2) (Fin 2) K)) := by
    ext x y
    simp only [tensorPower, Fin.prod_univ_two, Matrix.neg_apply, neg_mul_neg]
  rw [h, tensorPower_one]

private def positions : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 where
  toFun x := (x 0, x 1)
  invFun x := ![x.1, x.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := rfl

omit [Algebra ℚ K] [CharZero K] in
private theorem omega_tensor_alternating (a : Fin 2 → Fin 2) :
    ∑ b : Fin 2 → Fin 2, (∏ j, omegaMatrix (k := K) (a j) (b j)) * omegaMatrix (b 0) (b 1) =
      omegaMatrix (a 0) (a 1) := by
  let term (x : Fin 2 × Fin 2) := omegaMatrix (k := K) (a 0) x.1 * omegaMatrix (a 1) x.2 * omegaMatrix x.1 x.2
  have h : (∑ b : Fin 2 → Fin 2, (∏ j, omegaMatrix (k := K) (a j) (b j)) * omegaMatrix (b 0) (b 1)) =
      ∑ b, term b := by
    apply Fintype.sum_equiv positions
    intro b
    simp only [Fin.prod_univ_two, term]
    rfl
  rw [h, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two]
  have hFin (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hFin (a 0) with e0 | e0 <;> rcases hFin (a 1) with e1 | e1 <;> simp [term, e0, e1, omegaMatrix]

omit [CharZero K] in
theorem gramMatrix_fourfold_mulVec_polarizationVector :
    (gramMatrix : FourfoldMatrix K).mulVec polarizationVector = polarizationVector := by
  funext a
  simp only [Matrix.mulVec, dotProduct, gramMatrix, tensorPower, polarizationVector_factorMatrix,
    Mumford.ExteriorSquare.factorMatrix]
  simp_rw [← Finset.prod_mul_distrib]
  let f (l : Fin 3) (b : Fin 2 → Fin 2) :=
    (∏ j, omegaMatrix (k := K) (a l j) (b j)) * omegaMatrix (b 0) (b 1)
  change (∑ x : Fin 3 → Fin 2 → Fin 2, ∏ l, f l (x l)) = _
  rw [← Fintype.prod_sum f]
  apply Finset.prod_congr rfl
  intro l _
  exact omega_tensor_alternating (a l)

theorem gramMatrix_fourfold_fixes_trivialProjector :
    (gramMatrix : FourfoldMatrix K) * trivialExteriorProjector = trivialExteriorProjector := by
  let v : FourfoldWord → K := polarizationVector
  have hv : (gramMatrix : FourfoldMatrix K).mulVec v = v := gramMatrix_fourfold_mulVec_polarizationVector
  have hM : (gramMatrix : FourfoldMatrix K) * vecMulVec v v = vecMulVec v v := by
    ext x y
    change (∑ j, (gramMatrix : FourfoldMatrix K) x j * (v j * v y)) = v x * v y
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    change (gramMatrix : FourfoldMatrix K).mulVec v x * v y = v x * v y
    rw [hv]
  have hp : vecMulVec v v = (8 : K) • (trivialExteriorProjector : FourfoldMatrix K) := by
    simpa only [one_smul, one_pow, mul_one] using polarizationVector_rankOne (K := K) 1
  rw [hp, Matrix.mul_smul] at hM
  ext x y
  apply mul_left_cancel₀ (by norm_num : (8 : K) ≠ 0)
  exact congrFun₂ hM x y

omit [Algebra ℚ K] [CharZero K] in
private theorem reindexExterior_linear (P Q : Matrix TripleIndex TripleIndex K) (a b : K) :
    reindexExterior (a • P + b • Q) = a • reindexExterior P + b • reindexExterior Q := rfl

/-- The contraction-to-bilinear identification carries the two divisor
projectors to precisely the two matrices of divisor products. -/
theorem divisorProjector_to_bilinear (a b : K) :
    (gramMatrix : FourfoldMatrix K) * reindexExterior
        (a • extendCoefficients trivialProjector + b • extendCoefficients exteriorProjection) =
      a • trivialExteriorProjector + b • (gramMatrix * exteriorProjector) := by
  rw [reindexExterior_linear, reindexExterior_trivialProjector, reindexExterior_exteriorProjection,
    mul_add, Matrix.mul_smul, Matrix.mul_smul, gramMatrix_fourfold_fixes_trivialProjector]

/-- In the cup pairing convention, undoing the product Gram matrix
recovers the two divisor projectors with their original coefficients. -/
theorem divisorBilinear_to_projector (a b : K) :
    (gramMatrix : FourfoldMatrix K) * (a • trivialExteriorProjector + b • (gramMatrix * exteriorProjector)) =
      reindexExterior (a • extendCoefficients trivialProjector + b • extendCoefficients exteriorProjection) := by
  rw [← divisorProjector_to_bilinear, ← mul_assoc, gramMatrix_fourfold_sq, one_mul]

omit [Algebra ℚ K] [CharZero K] in
theorem exteriorBilinearComparison_injective : Function.Injective
    (fun P : Matrix TripleIndex TripleIndex K => (gramMatrix : FourfoldMatrix K) * reindexExterior P) := by
  intro P Q h
  have h' := congrArg ((gramMatrix : FourfoldMatrix K) * ·) h
  simp only [← mul_assoc, gramMatrix_fourfold_sq, one_mul] at h'
  ext x y
  obtain ⟨u, rfl⟩ := exteriorWordIndex.surjective x
  obtain ⟨v, rfl⟩ := exteriorWordIndex.surjective y
  exact congrFun₂ h' u v

/-- The two exceptional weight directions remain independent modulo the
divisor pairing matrices, in their actual cup-product convention. -/
theorem cubic_embedding_bilinear_independent {F : Type*} [Field F] [Algebra ℚ F]
    [FiniteDimensional ℚ F] (hdeg : Module.finrank ℚ F = 3)
    (σ : Fin 3 → F →ₐ[ℚ] K) (hσ : Function.Injective σ) (μ : F)
    (hμ : μ ∉ Set.range (algebraMap ℚ F)) (a b c d : K)
    (h : (gramMatrix : FourfoldMatrix K) * reindexExterior
          (splitWeightedExceptional (fun i => a * σ i μ + b * σ i (μ ^ 2))) =
        c • trivialExteriorProjector + d • (gramMatrix * exteriorProjector)) : a = 0 ∧ b = 0 := by
  apply cubic_embedding_weights_independent hdeg σ hσ μ hμ a b c d
  apply exteriorBilinearComparison_injective
  dsimp only
  rw [divisorProjector_to_bilinear]
  exact h

#print axioms reindexExterior_exteriorProjection
#print axioms reindexExterior_projectorSpan_supported
#print axioms gramMatrix_fourfold_sq
#print axioms gramMatrix_fourfold_fixes_trivialProjector
#print axioms divisorProjector_to_bilinear
#print axioms divisorBilinear_to_projector
#print axioms cubic_embedding_bilinear_independent

end

end Mumford.ExteriorInvariants
