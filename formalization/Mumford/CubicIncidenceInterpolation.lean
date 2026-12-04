import Mathlib

/-!
# The eight incidence planes in the witness configuration

The rows over the ordered points (0,ldots,7) are evaluations of the
degree-three Lagrange interpolation polynomial. The root bound gives
at most three incident planes at any nonzero vector. A linear
interpolation polynomial also gives a direction with prescribed
values on two distinct planes.
-/

namespace Mumford.Cubic

open Polynomial

noncomputable section

/-- The two sets of four factors of the branch equation. -/
abbrev IncidenceIndex := Fin 4 ⊕ Fin 4

def incidenceRow : IncidenceIndex → Fin 4 → ℤ
  | .inl i => fun j => if i = j then 1 else 0
  | .inr i => ![![-1, 4, -6, 4], ![-4, 15, -20, 10],
      ![-10, 36, -45, 20], ![-20, 70, -84, 35]] i

def witnessIncidence {R : Type*} [CommRing R] (j : IncidenceIndex) (y : Fin 4 → R) : R :=
  ∑ i, (incidenceRow j i : R) * y i

@[simp] theorem witnessIncidence_inl {R : Type*} [CommRing R] (j : Fin 4) (y : Fin 4 → R) :
    witnessIncidence (.inl j) y = y j := by
  simp [witnessIncidence, incidenceRow]

def witnessPointNat : IncidenceIndex → ℕ
  | .inl i => i.val
  | .inr i => i.val + 4

theorem witnessPointNat_injective : Function.Injective witnessPointNat := by
  rintro (i | i) (j | j) he
  · exact congrArg Sum.inl (Fin.ext he)
  · have hi := i.isLt
    change i.val = j.val + 4 at he
    omega
  · have hj := j.isLt
    change i.val + 4 = j.val at he
    omega
  · apply congrArg Sum.inr
    apply Fin.ext
    change i.val + 4 = j.val + 4 at he
    omega

variable {K : Type*} [Field K] [CharZero K]

def witnessPoint (K : Type*) [Field K] (j : IncidenceIndex) : K :=
  (witnessPointNat j : K)

theorem witnessPoint_injective :
    Function.Injective (witnessPoint K) :=
  Nat.cast_injective.comp witnessPointNat_injective

private def basisNodes (i : Fin 4) : K := (i.val : K)
private theorem basisNodes_injective : Function.Injective (basisNodes (K := K)) :=
  fun _ _ he => Fin.ext (Nat.cast_injective he)

private def witnessBasis (i : Fin 4) : K[X] :=
  ![C (-1 / 6 : K) * (X - 1) * (X - 2) * (X - 3),
    C (1 / 2 : K) * X * (X - 2) * (X - 3),
    C (-1 / 2 : K) * X * (X - 1) * (X - 3),
    C (1 / 6 : K) * X * (X - 1) * (X - 2)] i

omit [CharZero K] in
private theorem witnessBasis_natDegree_le (i : Fin 4) : (witnessBasis (K := K) i).natDegree ≤ 3 := by
  fin_cases i <;> simp [witnessBasis] <;> compute_degree!

private theorem witnessBasis_eval (j : IncidenceIndex) (i : Fin 4) :
    (witnessBasis i).eval (witnessPoint K j) = (incidenceRow j i : K) := by
  rcases j with j | j <;> fin_cases j <;> fin_cases i <;>
    norm_num [witnessBasis, witnessPoint, witnessPointNat, incidenceRow]

def witnessInterpolation (y : Fin 4 → K) : K[X] :=
  Lagrange.interpolate Finset.univ basisNodes y

private theorem witnessInterpolation_natDegree_le (y : Fin 4 → K) :
    (witnessInterpolation y).natDegree ≤ 3 := by
  apply natDegree_le_of_degree_le
  simpa [witnessInterpolation] using
    Lagrange.degree_interpolate_le y (s := Finset.univ) basisNodes_injective.injOn

theorem witnessInterpolation_eval (y : Fin 4 → K) (j : IncidenceIndex) :
    (witnessInterpolation y).eval (witnessPoint K j) = witnessIncidence j y := by
  let p : K[X] := ∑ i, C (y i) * witnessBasis i
  have hdeg : p.natDegree ≤ 3 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (witnessBasis_natDegree_le i)
  have heval (j : IncidenceIndex) : p.eval (witnessPoint K j) = witnessIncidence j y := by
    simp [p, witnessIncidence, eval_finsetSum, witnessBasis_eval, mul_comm]
  have hint : p = witnessInterpolation y := by
    apply Lagrange.eq_interpolate_of_eval_eq y basisNodes_injective.injOn
    · have hd : p.degree ≤ 3 := degree_le_of_natDegree_le hdeg
      simpa using hd.trans_lt (by norm_num : (3 : WithBot ℕ) < 4)
    · intro i _
      change p.eval (witnessPoint K (.inl i)) = y i
      rw [heval, witnessIncidence_inl]
  rw [hint] at heval
  exact heval j

def incidentPlanes (y : Fin 4 → K) : Finset IncidenceIndex := by
  classical
  exact Finset.univ.filter (fun j => witnessIncidence j y = 0)

omit [CharZero K] in
@[simp] theorem mem_incidentPlanes (y : Fin 4 → K) (j : IncidenceIndex) :
    j ∈ incidentPlanes y ↔ witnessIncidence j y = 0 := by
  classical
  simp [incidentPlanes]

theorem witnessIncidence_at_most_three (y : Fin 4 → K)
    (hy : y ≠ 0) : (incidentPlanes y).card ≤ 3 := by
  classical
  let p := witnessInterpolation y
  have hp : p ≠ 0 := by
    intro hzero
    apply hy
    funext i
    have he := witnessInterpolation_eval y (.inl i)
    rw [witnessIncidence_inl] at he
    simpa [← show p = witnessInterpolation y from rfl, hzero] using he.symm
  let s := incidentPlanes y
  change s.card ≤ 3
  calc
    s.card = (s.image (witnessPoint K)).card :=
      (Finset.card_image_of_injective _ witnessPoint_injective).symm
    _ ≤ p.roots.toFinset.card := by
      apply Finset.card_le_card
      intro a ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
      have hv := (mem_incidentPlanes y j).mp hj
      rw [Multiset.mem_toFinset, mem_roots hp]
      exact (witnessInterpolation_eval y j).trans hv
    _ ≤ p.roots.card := Multiset.toFinset_card_le p.roots
    _ ≤ p.natDegree := card_roots' p
    _ ≤ 3 := witnessInterpolation_natDegree_le y

theorem witnessIncidence_direction (i j : IncidenceIndex) (hij : i ≠ j) :
    ∃ v : Fin 4 → K, witnessIncidence i v = 1 ∧ witnessIncidence j v = 0 := by
  let a := witnessPoint K i
  let b := witnessPoint K j
  have hab : a - b ≠ 0 := sub_ne_zero.mpr (fun h => hij (witnessPoint_injective h))
  let f : K[X] := C (a - b)⁻¹ * (X - C b)
  let v : Fin 4 → K := fun k => f.eval (basisNodes k)
  have hdegree : f.natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le b)
  have hinterp : witnessInterpolation v = f := by
    symm
    apply Lagrange.eq_interpolate basisNodes_injective.injOn
    have hd : f.degree ≤ 1 := degree_le_of_natDegree_le hdegree
    simpa using hd.trans_lt (by norm_num : (1 : WithBot ℕ) < 4)
  refine ⟨v, ?_, ?_⟩
  · rw [← witnessInterpolation_eval, hinterp]
    simp [f, a, b, inv_mul_cancel₀ hab]
  · rw [← witnessInterpolation_eval, hinterp]
    simp [f, b]

end

end Mumford.Cubic
