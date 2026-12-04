import Mumford.ExteriorPolarizationComparison

/-! # The eight independent matchings in the four-slot cup coordinates -/

namespace Mumford.ExteriorInvariants

open Mumford.Contractions Mumford.BalancedInvariants Mumford.SlotInvariants

noncomputable section

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The Boolean crossing at each label is the corresponding permutation
of the two negative slots. -/
def crossingPermutation (p : Profile) : SlotPerm (Fin 3) (Fin 2) :=
  fun j => if p j then Equiv.swap 0 1 else 1

private def rationalStandard (i : Fin 2) : Plane ℚ :=
  if decide (i = 1) then (0, 1) else (1, 0)

private theorem rationalStandard_omega (i j : Fin 2) :
    algebraMap ℚ K (omega (rationalStandard i) (rationalStandard j)) =
      omega (standardVector (k := K) i) (standardVector j) := by
  fin_cases i <;> fin_cases j <;> norm_num [rationalStandard, standardVector, omega]

private theorem crossed_coordinates (p : Profile) (x y : FourfoldWord) :
    crossedPairingMatrix p (exteriorWordIndex x) (exteriorWordIndex y) =
      ∏ l : Fin 3, crossed (p l) ⟨rationalStandard (x l 0), rationalStandard (x l 1),
        rationalStandard (y l 0), rationalStandard (y l 1)⟩ := by
  unfold crossedPairingMatrix independentContraction
  apply Finset.prod_congr rfl
  intro j _
  fin_cases j <;> rfl

/-- The crossed contraction of Example 4.1 is exactly the matching
matrix obtained by permuting the selected negative label slots. -/
theorem reindex_crossedPairingMatrix (p : Profile) :
    reindexExterior (Contractions.extendCoefficients (K := K) (crossedPairingMatrix p)) =
      pairingMatrix (crossingPermutation p) := by
  ext x y
  change algebraMap ℚ K (crossedPairingMatrix p (exteriorWordIndex x) (exteriorWordIndex y)) = _
  rw [crossed_coordinates, map_prod, pairingMatrix_eq_labelwisePairing, labelwisePairing]
  apply Finset.prod_congr rfl
  intro j _
  cases hp : p j
  · simp only [hp, crossingPermutation, crossed, permutationPairing, Fin.prod_univ_two,
      Bool.false_eq_true, if_false, Equiv.Perm.one_apply, map_mul, rationalStandard_omega]
  · simp only [hp, crossingPermutation, crossed, permutationPairing, Fin.prod_univ_two,
      ite_true, Equiv.swap_apply_left, Equiv.swap_apply_right, map_mul, rationalStandard_omega]

/-- The uncrossed matching puts the Boolean product form into the
normal order for the exterior cup. -/
theorem reindex_productGram :
    reindexExterior (Contractions.extendCoefficients (K := K) productGram) = (gramMatrix : FourfoldMatrix K) := by
  have h : productGram = crossedPairingMatrix (fun _ => false) := by
    ext x y
    rw [crossedPairingMatrix, independentContraction, Fin.prod_univ_three]
    rfl
  rw [h, reindex_crossedPairingMatrix]
  change pairingMatrix (1 : SlotPerm (Fin 3) (Fin 2)) = _
  have hperm : permutationMatrix (R := K) (D := Fin 2) (1 : SlotPerm (Fin 3) (Fin 2)) = 1 :=
    (permutationMatrixHom (R := K) (D := Fin 2) (L := Fin 3) (I := Fin 2)).map_one
  rw [pairingMatrix, inv_one, hperm, mul_one]

/-- Lowering the operator of a crossed contraction by the product
polarization recovers the actual matrix of the independent matching. -/
theorem lower_crossedEndomorphism (p : Profile) :
    (gramMatrix : FourfoldMatrix K) * reindexExterior
        (Contractions.extendCoefficients (K := K) (crossedEndomorphism p)) =
      pairingMatrix (crossingPermutation p) := by
  let G := Contractions.extendCoefficients (K := K) productGram
  let P := Contractions.extendCoefficients (K := K) (crossedPairingMatrix p)
  have hgp : reindexExterior (G * P) = reindexExterior G * reindexExterior P :=
    (Matrix.reindexAlgEquiv K K exteriorWordIndex.symm).map_mul G P
  have hm : Contractions.extendCoefficients (K := K) (crossedEndomorphism p) = G * P :=
    Matrix.map_mul
  rw [hm, hgp, reindex_productGram (K := K), ← mul_assoc, gramMatrix_fourfold_sq, one_mul]
  exact reindex_crossedPairingMatrix p

#print axioms reindex_crossedPairingMatrix
#print axioms lower_crossedEndomorphism

end

end Mumford.ExteriorInvariants
