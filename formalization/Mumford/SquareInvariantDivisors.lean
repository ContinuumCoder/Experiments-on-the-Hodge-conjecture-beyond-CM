import Mumford.BalancedInvariants

/-! # The three degree-two directions on the square of the tensor standard -/

namespace Mumford.SquareInvariantDivisors

open Matrix Mumford.BalancedInvariants Mumford.SlotInvariants

noncomputable section

variable (K : Type*) [Field K] [CharZero K]

private abbrev W := SplitWord (Fin 3) (Fin 1)
private abbrev J : Matrix W W K := gramMatrix

private theorem omega_reverse (x y : Fin 2) : omegaMatrix (k := K) y x = -omegaMatrix x y := by
  fin_cases x <;> fin_cases y <;> simp [omegaMatrix]

private theorem gram_skew : (J K).transpose = -(J K) := by
  ext x y
  change (J K) y x = -((J K) x y)
  simp only [J, gramMatrix, tensorPower, Fin.prod_univ_three, Fin.prod_univ_one]
  rw [omega_reverse K (x 0 0) (y 0 0), omega_reverse K (x 1 0) (y 1 0),
    omega_reverse K (x 2 0) (y 2 0)]
  ring

private theorem gram_nonzero : J K ≠ 0 := by
  intro h
  have hh := congrArg (fun B : Matrix W W K => B (fun _ _ => 0) (fun _ _ => 1)) h
  simpa [J, gramMatrix, tensorPower, omegaMatrix] using hh

/-- The coefficients of an alternating form on copies of the tensor standard
are symmetric in the copy indices. Each block is a scalar polarization. -/
theorem invariant_alternating_blocks {ι : Type*} (F : ι → ι → Matrix W W K)
    (hskew : ∀ i j, F i j = -(F j i).transpose)
    (hinv : ∀ i j (M : Fin 3 → Matrix (Fin 2) (Fin 2) K), (∀ l, (M l).det = 1) →
      (tensorPower (I := Fin 1) M).transpose * F i j * tensorPower (I := Fin 1) M = F i j) :
    ∃ c : ι → ι → K, (∀ i j, c i j = c j i) ∧ ∀ i j, F i j = c i j • J K := by
  have hc (i j : ι) : ∃ c : K, c • J K = F i j :=
    (one_slot_invariant_iff_scalar_gram (F i j)).1 (hinv i j)
  choose c h using hc
  refine ⟨c, ?_, fun i j => (h i j).symm⟩
  intro i j
  apply smul_left_injective K (gram_nonzero K)
  calc
    _ = F i j := h i j
    _ = -(F j i).transpose := hskew i j
    _ = c j i • J K := by
      rw [← h j i, Matrix.transpose_smul, gram_skew, smul_neg, neg_neg]

/-- For two copies, there are two diagonal polarizations and one mixed polarization. -/
theorem square_invariant_alternating_blocks (F : Fin 2 → Fin 2 → Matrix W W K)
    (hskew : ∀ i j, F i j = -(F j i).transpose)
    (hinv : ∀ i j (M : Fin 3 → Matrix (Fin 2) (Fin 2) K), (∀ l, (M l).det = 1) →
      (tensorPower (I := Fin 1) M).transpose * F i j * tensorPower (I := Fin 1) M = F i j) :
    ∃ a b c : K, F 0 0 = a • J K ∧ F 0 1 = b • J K ∧ F 1 0 = b • J K ∧ F 1 1 = c • J K := by
  obtain ⟨d, hd, hs⟩ := invariant_alternating_blocks K F hskew hinv
  exact ⟨d 0 0, d 0 1, d 1 1, hs 0 0, hs 0 1, (hs 1 0).trans (congrArg (fun x => x • J K) (hd 1 0)), hs 1 1⟩

#print axioms square_invariant_alternating_blocks

end

end Mumford.SquareInvariantDivisors
