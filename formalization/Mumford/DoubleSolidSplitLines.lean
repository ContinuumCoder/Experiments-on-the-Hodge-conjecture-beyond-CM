import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A line in a quartic double cover splits when the cubic and quartic
coefficients of the line equation agree with those of a quadratic square. -/

namespace Mumford.DoubleSolidSplitLines

open MvPolynomial
open scoped Polynomial

noncomputable section

private abbrev P := MvPolynomial (Fin 3) ℂ

private def kill (n : ℕ) : P →+* P :=
  eval₂Hom C (fun i : Fin 3 => if i.val < n then 0 else X i)

private abbrev killedVariables (n : ℕ) : Ideal P := RingHom.ker (kill n)

private instance (n : ℕ) : (killedVariables n).IsPrime := RingHom.ker_isPrime (kill n)

private theorem kill_X (n : ℕ) (i : Fin 3) : kill n (X i) =
    if i.val < n then 0 else X i := by
  simp [kill]

private theorem kill_C (n : ℕ) (a : ℂ) : kill n (C a) = C a := by simp [kill]

private theorem kill_comp {a b : ℕ} (h : a ≤ b) : (kill b).comp (kill a) = kill b := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [kill_C]
  · intro i
    by_cases hi : i.val < a
    · simp [kill_X, hi, lt_of_lt_of_le hi h]
    · simp [kill_X, hi]

private theorem killedVariables_succ (n : ℕ) (hn : n < 3) :
    killedVariables n < killedVariables (n + 1) := by
  apply lt_of_le_of_ne
  · intro a ha
    change kill n a = 0 at ha
    change kill (n + 1) a = 0
    rw [← kill_comp (Nat.le_succ n), RingHom.comp_apply, ha, map_zero]
  · intro h
    let j : Fin 3 := ⟨n,hn⟩
    have h₁ : (X j : P) ∈ killedVariables (n + 1) := by
      change kill (n + 1) (X j) = 0
      rw [kill_X, ite_eq_left (Nat.lt_succ_self n)]
    have h₀ : (X j : P) ∉ killedVariables n := by
      change kill n (X j) ≠ 0
      rw [kill_X, ite_eq_right (Nat.lt_irrefl n)]
      exact X_ne_zero j
    exact h₀ (h ▸ h₁)

private theorem killedVariables_three : killedVariables 3 = vanishingIdeal ℂ ({0} : Set (Fin 3 → ℂ)) := by
  have h : kill 3 = C.comp (eval (0 : Fin 3 → ℂ)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [kill_C]
    · intro i
      simp [kill_X, i.isLt]
  ext f
  rw [mem_vanishingIdeal_singleton_iff]
  change kill 3 f = 0 ↔ eval (0 : Fin 3 → ℂ) f = 0
  rw [h, RingHom.comp_apply]
  exact map_eq_zero_iff _ (C_injective (Fin 3) ℂ)

private theorem origin_height : 3 ≤ (vanishingIdeal ℂ ({0} : Set (Fin 3 → ℂ))).height := by
  rw [← killedVariables_three]
  have h₁ := Ideal.height_add_one_le_of_lt_of_isPrime (killedVariables_succ 0 (by decide))
  have h₂ := Ideal.height_add_one_le_of_lt_of_isPrime (killedVariables_succ 1 (by decide))
  have h₃ := Ideal.height_add_one_le_of_lt_of_isPrime (killedVariables_succ 2 (by decide))
  calc
    3 = 0 + 1 + 1 + 1 := by norm_num
    _ ≤ (killedVariables 0).height + 1 + 1 + 1 := by gcongr; exact bot_le
    _ ≤ (killedVariables 1).height + 1 + 1 := add_le_add_left (add_le_add_left h₁ _) _
    _ ≤ (killedVariables 2).height + 1 := add_le_add_left h₂ _
    _ ≤ (killedVariables 3).height := h₃

/-- Two affine equations through the origin in three variables have
a common point away from the origin. -/
theorem exists_nonzero_common_zero (F G : P) (hF : eval 0 F = 0) (hG : eval 0 G = 0) :
    ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ eval v F = 0 ∧ eval v G = 0 := by
  classical
  by_contra! hn
  let J : Ideal P := vanishingIdeal ℂ ({0} : Set (Fin 3 → ℂ))
  let I : Ideal P := Ideal.span ({F, G} : Set P)
  have hZ : zeroLocus ℂ I = {0} := by
    rw [show I = Ideal.span ({F, G} : Set P) from rfl, zeroLocus_span]
    ext v
    change (∀ f ∈ ({F, G} : Set P), eval v f = 0) ↔ v = 0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    exact ⟨fun hv => by by_contra h; exact hn v h hv.1 hv.2,
      fun h => h.symm ▸ ⟨hF, hG⟩⟩
  have hR : I.radical = J := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), hZ]
  have hI : I ≤ J := hR ▸ Ideal.le_radical
  obtain ⟨p,hp,hpJ⟩ := Ideal.exists_minimalPrimes_le hI
  have hJp : J ≤ p := by
    calc
      J = I.radical := hR.symm
      _ ≤ p.radical := Ideal.radical_mono hp.le
      _ = p := hp.isPrime.radical
  obtain rfl : p = J := le_antisymm hpJ hJp
  have hb : J.height ≤ 2 := by
    let A : Finset P := {F,G}
    have hA : (A : Set P) = {F,G} := by simp [A]
    have h : J ∈ (Ideal.span (A : Set P)).minimalPrimes := hA.symm ▸ hp
    have hcard : A.card ≤ 2 := (Finset.card_insert_le F {G}).trans_eq (by simp)
    exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset h).trans (by exact_mod_cast hcard)
  have he : (3 : ℕ∞) ≤ 2 := (origin_height).trans hb
  norm_num at he

/-- There is a nonzero direction in which the quartic is a square.
The coefficients are those of the restriction along an affine line
through a point away from the branch locus. -/
theorem exists_split_quartic_direction (a : ℂ) (ha : a ≠ 0) (B C₂ D E : P)
    (hB : eval 0 B = 0) (hC : eval 0 C₂ = 0) (hD : eval 0 D = 0) (hE : eval 0 E = 0) :
    ∃ (v : Fin 3 → ℂ) (u w : ℂ), v ≠ 0 ∧
      Polynomial.C (a ^ 2) + Polynomial.C (eval v B) * Polynomial.X +
        Polynomial.C (eval v C₂) * Polynomial.X ^ 2 +
        Polynomial.C (eval v D) * Polynomial.X ^ 3 +
        Polynomial.C (eval v E) * Polynomial.X ^ 4 =
      (Polynomial.C a + Polynomial.C u * Polynomial.X + Polynomial.C w * Polynomial.X ^ 2) ^ 2 := by
  let k := (2 * a)⁻¹
  let U : P := C k * B
  let W : P := C k * (C₂ - U ^ 2)
  let F := D - C 2 * U * W
  let G := E - W ^ 2
  have hF : eval 0 F = 0 := by
    simp only [F, U, W, map_sub, map_mul, map_pow, eval_C, hB, hC, hD, mul_zero,
      sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hG : eval 0 G = 0 := by
    simp only [G, U, W, map_sub, map_mul, map_pow, eval_C, hB, hC, hE, mul_zero,
      sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  obtain ⟨v,hv,h₃,h₄⟩ := exists_nonzero_common_zero F G hF hG
  let u := eval v U
  let w := eval v W
  have hk : 2 * a * k = 1 := mul_inv_cancel₀ (mul_ne_zero (by norm_num) ha)
  have hu : eval v B = 2 * a * u := by
    simp only [u, U, map_mul, eval_C, ← mul_assoc, hk, one_mul]
  have hw : eval v C₂ = 2 * a * w + u ^ 2 := by
    change eval v C₂ = 2 * a * eval v W + u ^ 2
    simp only [W, map_mul, map_sub, map_pow, eval_C, ← mul_assoc, hk, one_mul]
    exact (sub_add_cancel _ _).symm
  have hd : eval v D = 2 * u * w := sub_eq_zero.mp (by simpa [F, u, w] using h₃)
  have he : eval v E = w ^ 2 := sub_eq_zero.mp (by simpa [G, w] using h₄)
  refine ⟨v,u,w,hv,?_⟩
  simp only [hu, hw, hd, he, map_add, map_mul, map_pow, map_ofNat]
  ring

#print axioms exists_nonzero_common_zero
#print axioms exists_split_quartic_direction

end
end Mumford.DoubleSolidSplitLines
