import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Nullstellensatz

/-! A finite system over an algebraically closed field with fewer equations
than variables cannot have the origin as its only zero. -/

namespace Mumford

open MvPolynomial

noncomputable section

variable {k : Type*} [Field k] {n : ℕ}

private abbrev R (k : Type*) [Field k] (n : ℕ) := MvPolynomial (Fin n) k

private def eraseVariables (i : ℕ) : R k n →+* R k n :=
  eval₂Hom C (fun j : Fin n => if j.val < i then 0 else X j)

private abbrev coordinateIdeal (k : Type*) [Field k] (n i : ℕ) : Ideal (R k n) :=
  RingHom.ker (eraseVariables i)

private instance (i : ℕ) : (coordinateIdeal k n i).IsPrime :=
  RingHom.ker_isPrime (eraseVariables i)

private theorem eraseVariables_comp {i j : ℕ} (h : i ≤ j) :
    (eraseVariables j : R k n →+* R k n).comp (eraseVariables i) = eraseVariables j := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [eraseVariables]
  · intro a
    by_cases ha : a.val < i
    · simp [eraseVariables, ha, lt_of_lt_of_le ha h]
    · simp [eraseVariables, ha]

private theorem coordinateIdeal_succ (i : ℕ) (hi : i < n) :
    coordinateIdeal k n i < coordinateIdeal k n (i + 1) := by
  apply lt_of_le_of_ne
  · intro a ha
    change (eraseVariables i : R k n →+* R k n) a = 0 at ha
    change (eraseVariables (i + 1) : R k n →+* R k n) a = 0
    rw [← eraseVariables_comp (Nat.le_succ i), RingHom.comp_apply, ha, map_zero]
  · intro h
    let j : Fin n := ⟨i, hi⟩
    have hj : (X j : R k n) ∈ coordinateIdeal k n (i + 1) := by
      change eraseVariables (i + 1) (X j : R k n) = 0
      simp [eraseVariables, j]
    have h₀ : (X j : R k n) ∉ coordinateIdeal k n i := by
      change eraseVariables i (X j : R k n) ≠ 0
      simp [eraseVariables, j]
    exact h₀ (h ▸ hj)

private theorem coordinateIdeal_height (i : ℕ) (hi : i ≤ n) :
    (i : ℕ∞) ≤ (coordinateIdeal k n i).height := by
  induction i with
  | zero => exact bot_le
  | succ i ih =>
    calc
      (↑(i + 1) : ℕ∞) = (i : ℕ∞) + 1 := by exact Nat.cast_succ i
      _ ≤ (coordinateIdeal k n i).height + 1 := add_le_add_left (ih (Nat.le_of_succ_le hi)) 1
      _ ≤ (coordinateIdeal k n (i + 1)).height :=
        Ideal.height_add_one_le_of_lt_of_isPrime (coordinateIdeal_succ i (Nat.lt_of_succ_le hi))

private theorem coordinateIdeal_eq_origin :
    coordinateIdeal k n n = vanishingIdeal k ({0} : Set (Fin n → k)) := by
  have h : (eraseVariables n : R k n →+* R k n) = C.comp (eval (0 : Fin n → k)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [eraseVariables]
    · intro i
      simp [eraseVariables]
  ext f
  rw [mem_vanishingIdeal_singleton_iff]
  change eraseVariables n f = 0 ↔ eval (0 : Fin n → k) f = 0
  rw [h, RingHom.comp_apply]
  exact map_eq_zero_iff _ (C_injective (Fin n) k)

/-- If fewer than `n` polynomials in `n` variables vanish at the origin,
they have a common zero away from the origin. -/
theorem exists_nonzero_zero_of_fewer_equations [IsAlgClosed k] {m : ℕ} (hm : m < n)
    (f : Fin m → MvPolynomial (Fin n) k) (hf : ∀ i, eval 0 (f i) = 0) :
    ∃ x : Fin n → k, x ≠ 0 ∧ ∀ i, eval x (f i) = 0 := by
  classical
  by_contra! hn
  let Z := vanishingIdeal k ({0} : Set (Fin n → k))
  let I := Ideal.span (Set.range f)
  have hZ : zeroLocus k I = {0} := by
    rw [show I = Ideal.span (Set.range f) from rfl, zeroLocus_span]
    ext x
    change (∀ y ∈ Set.range f, eval x y = 0) ↔ x = 0
    constructor
    · intro hx
      by_contra h
      obtain ⟨i, hi⟩ := hn x h
      exact hi (hx _ ⟨i, rfl⟩)
    · rintro rfl y ⟨i, rfl⟩
      exact hf i
  have hrad : I.radical = Z := by rw [← vanishingIdeal_zeroLocus_eq_radical (K := k), hZ]
  obtain ⟨p, hp, hpZ⟩ := Ideal.exists_minimalPrimes_le (hrad ▸ Ideal.le_radical)
  have hp' : Z ≤ p := hrad.symm.trans_le ((Ideal.radical_mono hp.le).trans_eq hp.isPrime.radical)
  obtain rfl : p = Z := le_antisymm hpZ hp'
  let S := Finset.univ.image f
  have hS : (↑S : Set (R k n)) = Set.range f := by
    ext a
    simp [S]
  have hHeight := Ideal.height_le_card_of_mem_minimalPrimes_span_finset
    (hS.symm ▸ hp : Z ∈ (Ideal.span (↑S : Set (R k n))).minimalPrimes)
  have hc : S.card ≤ m := (Finset.card_image_le).trans_eq (by simp)
  have hOrigin : (n : ℕ∞) ≤ Z.height := by
    change (n : ℕ∞) ≤ (vanishingIdeal k ({0} : Set (Fin n → k))).height
    rw [← coordinateIdeal_eq_origin]
    exact coordinateIdeal_height n (le_refl n)
  exact (not_le_of_gt (show (m : ℕ∞) < n by exact_mod_cast hm))
    (hOrigin.trans (hHeight.trans (by exact_mod_cast hc)))

#print axioms exists_nonzero_zero_of_fewer_equations

end
end Mumford
