import Mumford.MixedDivisorSquare
import Mumford.Contractions

/-! # The trivial projector in the normalized exterior-square basis -/

namespace Mumford.ExteriorInvariants

open Mumford.Contractions Matrix
open Mumford.BalancedInvariants Mumford.SlotInvariants

noncomputable section

private def bit : Fin 2 ≃ Bool where
  toFun i := decide (i = 1)
  invFun t := if t then 1 else 0
  left_inv i := by fin_cases i <;> decide
  right_inv t := by cases t <;> decide

/-- Regroup the binary coordinates of the two exterior slots by their
three standard representations. -/
def exteriorWordIndex : FourfoldWord ≃ TripleIndex where
  toFun x := (( (bit (x 0 0), bit (x 0 1)), (bit (x 1 0), bit (x 1 1))), (bit (x 2 0), bit (x 2 1)))
  invFun x := ![![bit.symm x.1.1.1, bit.symm x.1.1.2],
    ![bit.symm x.1.2.1, bit.symm x.1.2.2], ![bit.symm x.2.1, bit.symm x.2.2]]
  left_inv x := by
    funext j i
    fin_cases j <;> fin_cases i <;> exact bit.symm_apply_apply _
  right_inv x := by
    rcases x with ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨e, f⟩⟩
    apply Prod.ext
    · apply Prod.ext <;> apply Prod.ext <;> exact bit.apply_symm_apply _
    · apply Prod.ext <;> exact bit.apply_symm_apply _

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The coordinates of the alternating vector after extending coefficients. -/
def polarizationVector (x : FourfoldWord) : K :=
  algebraMap ℚ K (trivialExteriorVector (exteriorWordIndex x))

/-- The projector written in the same word order as the exterior cup comparison. -/
def trivialExteriorProjector : FourfoldMatrix K :=
  fun x y => algebraMap ℚ K (trivialProjector (exteriorWordIndex x) (exteriorWordIndex y))

/-- The rank-one tensor of a scalar multiple of the polarization vector
is the same scalar square, times 8, times the trivial block projector. -/
theorem polarizationVector_rankOne (a : K) :
    Matrix.vecMulVec (a • polarizationVector) (a • polarizationVector) =
      (8 * a ^ 2) • (trivialExteriorProjector : FourfoldMatrix K) := by
  have hnorm : (8 : K) * algebraMap ℚ K (1 / 8 : ℚ) = 1 := by
    rw [← map_ofNat (algebraMap ℚ K) 8, ← map_mul]
    norm_num
  ext x y
  change (a * polarizationVector x) * (a * polarizationVector y) =
    (8 * a ^ 2) * algebraMap ℚ K (trivialProjector (exteriorWordIndex x) (exteriorWordIndex y))
  rw [trivialProjector_rankOne]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec, Matrix.of_apply, map_mul]
  change _ = (8 * a ^ 2) * (algebraMap ℚ K (1 / 8 : ℚ) * (polarizationVector x * polarizationVector y))
  calc
    _ = a ^ 2 * (polarizationVector x * polarizationVector y) := by ring
    _ = _ := by linear_combination -(a ^ 2 * (polarizationVector x * polarizationVector y)) * hnorm

private abbrev OneWord := SplitWord (Fin 3) (Fin 1)

private def splitPositions : FourfoldWord ≃ OneWord × OneWord where
  toFun x := (fun l _ => x l 0, fun l _ => x l 1)
  invFun p := fun l => ![p.1 l 0, p.2 l 0]
  left_inv x := by funext l j; fin_cases j <;> rfl
  right_inv x := by
    apply Prod.ext <;> funext l j <;> fin_cases j <;> rfl

private theorem tensorPower_by_positions (M : Fin 3 → Matrix (Fin 2) (Fin 2) K)
    (x y : OneWord × OneWord) :
    tensorPower (I := Fin 2) M (splitPositions.symm x) (splitPositions.symm y) =
      tensorPower (I := Fin 1) M x.1 y.1 * tensorPower (I := Fin 1) M x.2 y.2 := by
  simp only [tensorPower, Fin.prod_univ_two, Fin.prod_univ_one]
  rw [Finset.prod_mul_distrib]
  rfl

private theorem pairingMatrix_mul_positions (M : Fin 3 → Matrix (Fin 2) (Fin 2) K)
    (d : FourfoldWord → K) (x y : OneWord) :
    let F : Matrix OneWord OneWord K := fun i j => d (splitPositions.symm (i, j))
    let T := tensorPower (I := Fin 1) M
    (T * F * T.transpose) x y =
      (tensorPower (I := Fin 2) M).mulVec d (splitPositions.symm (x, y)) := by
  let T := tensorPower (I := Fin 1) M
  let term (p : OneWord × OneWord) := T x p.1 * d (splitPositions.symm p) * T y p.2
  calc
    _ = ∑ p : OneWord × OneWord, term p := by
      change (∑ j : OneWord, (∑ i : OneWord, T x i * d (splitPositions.symm (i, j))) * T y j) = _
      simp only [Finset.sum_mul, Fintype.sum_prod_type, term]
      exact Finset.sum_comm
    _ = _ := by
      symm
      change (∑ a : FourfoldWord,
        tensorPower M (splitPositions.symm (x, y)) a * d a) = _
      refine Fintype.sum_equiv splitPositions _ _ fun a => ?_
      rw [← splitPositions.symm_apply_apply a, tensorPower_by_positions]
      simp [term, T, mul_right_comm]

private theorem polarizationVector_as_gram (x y : OneWord) :
    (polarizationVector : FourfoldWord → K) (splitPositions.symm (x, y)) =
      (gramMatrix : Matrix OneWord OneWord K) x y := by
  have h (a b : Fin 2) : algebraMap ℚ K (alternatingPairVector (bit a, bit b)) =
      omegaMatrix (k := K) a b := by
    fin_cases a <;> fin_cases b <;>
      simp [bit, alternatingPairVector, omegaMatrix, map_neg]
  simp only [polarizationVector, trivialExteriorVector, gramMatrix, tensorPower,
    Fin.prod_univ_three, Fin.prod_univ_one, map_mul]
  change algebraMap ℚ K (alternatingPairVector (bit (x 0 0), bit (y 0 0))) *
      algebraMap ℚ K (alternatingPairVector (bit (x 1 0), bit (y 1 0))) *
      algebraMap ℚ K (alternatingPairVector (bit (x 2 0), bit (y 2 0))) = _
  rw [h, h, h]

/-- Regrouping the two positions in the alternating vector gives the
product of the three standard alternating pairings. -/
theorem polarizationVector_factorMatrix (w : FourfoldWord) :
    (polarizationVector : FourfoldWord → K) w =
      Mumford.ExteriorSquare.factorMatrix (fun _ => omegaMatrix (k := K))
        (fun l => w l 0) (fun l => w l 1) := by
  have h := polarizationVector_as_gram (K := K) (splitPositions w).1 (splitPositions w).2
  rw [splitPositions.symm_apply_apply] at h
  simpa only [gramMatrix, tensorPower, Fin.prod_univ_one, splitPositions,
    Equiv.coe_fn_mk, Mumford.ExteriorSquare.factorMatrix] using h

/-- The polarization vector spans the fixed subspace in the tensor
square of the three independent split standards. -/
theorem exists_smul_polarizationVector_of_fixed [CharZero K] (d : FourfoldWord → K)
    (hfix : ∀ M : Fin 3 → Matrix (Fin 2) (Fin 2) K, (∀ l, (M l).det = 1) →
      (tensorPower (I := Fin 2) M).mulVec d = d) :
    ∃ a : K, d = a • polarizationVector := by
  let F : Matrix OneWord OneWord K := fun x y => d (splitPositions.symm (x, y))
  obtain ⟨a, h⟩ := (one_slot_invariant_iff_scalar_gram F).1 (by
    intro M hM
    let N (j : Fin 3) := (M j).transpose
    have hN (j : Fin 3) : (N j).det = 1 := (Matrix.det_transpose (M j)).trans (hM j)
    have ht : tensorPower (I := Fin 1) N = (tensorPower (I := Fin 1) M).transpose := rfl
    ext i j
    have he : (tensorPower (I := Fin 1) N * F * (tensorPower (I := Fin 1) N).transpose) i j =
        (tensorPower (I := Fin 2) N).mulVec d (splitPositions.symm (i, j)) :=
      pairingMatrix_mul_positions N d i j
    rw [ht, Matrix.transpose_transpose, hfix N hN] at he
    exact he)
  refine ⟨a, ?_⟩
  funext w
  obtain ⟨⟨x, y⟩, rfl⟩ := splitPositions.symm.surjective w
  change F x y = a * polarizationVector (splitPositions.symm (x, y))
  rw [← h, polarizationVector_as_gram]
  rfl

#print axioms polarizationVector_rankOne
#print axioms exists_smul_polarizationVector_of_fixed

end

end Mumford.ExteriorInvariants
