import MumfordUpstream.CubicMeromorphicGerms

/-! Taylor coefficients of an actual polynomial germ are detected modulo
powers of the maximal ideal by the native coordinate derivations. -/

namespace MumfordUpstream.CubicAnalyticJets

open MvPolynomial
open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs

noncomputable section

private theorem derivative_mem_origin_power {n : ℕ} (i : Fin n) (k : ℕ) (f : OriginGerm n)
    (hf : f ∈ originIdeal n ^ (k + 1)) : derivativeGerm i f ∈ originIdeal n ^ k := by
  induction k generalizing f with
  | zero => simp [Ideal.one_eq_top]
  | succ k ih =>
      rw [pow_succ'] at hf
      refine Submodule.mul_induction_on hf ?_ ?_
      · intro a ha b hb
        rw [derivativeGerm_mul]
        apply Ideal.add_mem
        · rw [pow_succ']
          exact Ideal.mul_mem_mul ha (ih b hb)
        · rw [mul_comm]
          exact Ideal.mul_mem_left _ _ hb
      · intro a b ha hb
        rw [derivativeGerm_add]
        exact Ideal.add_mem _ ha hb

private def derivativeWord {n : ℕ} (w : List (Fin n)) (f : OriginGerm n) : OriginGerm n :=
  match w with
  | [] => f
  | i :: s => derivativeWord s (derivativeGerm i f)

private def polynomialDerivativeWord {n : ℕ} (w : List (Fin n)) (f : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
  match w with
  | [] => f
  | i :: s => polynomialDerivativeWord s (pderiv i f)

private theorem derivativeWord_mem_origin_power {n : ℕ} (w : List (Fin n)) (k : ℕ) (f : OriginGerm n)
    (hf : f ∈ originIdeal n ^ (k + w.length)) : derivativeWord w f ∈ originIdeal n ^ k := by
  induction w generalizing f with
  | nil => exact hf
  | cons i s ih =>
      have hs : derivativeGerm i f ∈ originIdeal n ^ (k + s.length) :=
        derivative_mem_origin_power i _ f (by simpa only [List.length_cons, Nat.add_assoc] using hf)
      exact ih _ hs

private theorem derivativeWord_polynomialGerm {n : ℕ} (w : List (Fin n)) (P : MvPolynomial (Fin n) ℂ) :
    derivativeWord w (polynomialGerm n P) = polynomialGerm n (polynomialDerivativeWord w P) := by
  induction w generalizing P with
  | nil => rfl
  | cons i s ih =>
      rw [derivativeWord, derivativeGerm_polynomial, polynomialDerivativeWord, ih]

private def wordExponent {n : ℕ} (w : List (Fin n)) : Fin n →₀ ℕ :=
  match w with
  | [] => 0
  | i :: s => wordExponent s + Finsupp.single i 1

private def wordFactor {n : ℕ} (w : List (Fin n)) (m : Fin n →₀ ℕ) : ℕ :=
  match w with
  | [] => 1
  | i :: s => (m i + wordExponent s i + 1) * wordFactor s m

private theorem wordFactor_pos {n : ℕ} (w : List (Fin n)) (m : Fin n →₀ ℕ) : 0 < wordFactor w m := by
  induction w with
  | nil => simp [wordFactor]
  | cons i s ih => exact Nat.mul_pos (Nat.succ_pos _) ih

private theorem coeff_polynomialDerivativeWord {n : ℕ} (w : List (Fin n)) (P : MvPolynomial (Fin n) ℂ)
    (m : Fin n →₀ ℕ) :
    (polynomialDerivativeWord w P).coeff m = P.coeff (m + wordExponent w) * (wordFactor w m : ℂ) := by
  induction w generalizing P with
  | nil => simp [polynomialDerivativeWord, wordExponent, wordFactor]
  | cons i s ih =>
      rw [polynomialDerivativeWord, ih, coeff_pderiv]
      simp only [wordExponent, wordFactor, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Finsupp.add_apply, add_assoc, mul_assoc]

private theorem wordExponent_append {n : ℕ} (a b : List (Fin n)) :
    wordExponent (a ++ b) = wordExponent a + wordExponent b := by
  induction a with
  | nil => simp [wordExponent]
  | cons i a ih => simp [wordExponent, ih, add_comm, add_left_comm]

private theorem wordExponent_replicate {n : ℕ} (i : Fin n) (r : ℕ) :
    wordExponent (List.replicate r i) = Finsupp.single i r := by
  induction r with
  | zero => simp [wordExponent]
  | succ r ih => rw [List.replicate_succ, wordExponent, ih, ← Finsupp.single_add]

private def wordFor (d : Fin 3 →₀ ℕ) : List (Fin 3) :=
  List.replicate (d 0) 0 ++ List.replicate (d 1) 1 ++ List.replicate (d 2) 2

private theorem wordFor_exponent (d : Fin 3 →₀ ℕ) : wordExponent (wordFor d) = d := by
  simp only [wordFor, wordExponent_append, wordExponent_replicate]
  ext i
  fin_cases i <;> simp

private theorem wordFor_length (d : Fin 3 →₀ ℕ) : (wordFor d).length = d.degree := by
  simp [wordFor, Finsupp.degree_eq_sum, Fin.sum_univ_three, add_assoc]

/-- The low-degree coefficients of a polynomial germ vanish if the germ is
in the indicated actual power of the maximal ideal. -/
theorem polynomialGerm_coeff_eq_zero_of_origin_power (P : MvPolynomial (Fin 3) ℂ) (k : ℕ)
    (hP : polynomialGerm 3 P ∈ originIdeal 3 ^ k) (d : Fin 3 →₀ ℕ) (hd : d.degree < k) : P.coeff d = 0 := by
  let w := wordFor d
  have hlen : w.length = d.degree := wordFor_length d
  have hm : polynomialGerm 3 P ∈ originIdeal 3 ^ (1 + w.length) :=
    (Ideal.pow_le_pow_right (by omega)) hP
  have hz := derivativeWord_mem_origin_power w 1 (polynomialGerm 3 P) hm
  rw [pow_one, mem_originIdeal, derivativeWord_polynomialGerm, polynomialGerm_value,
    eval_zero, constantCoeff_eq, coeff_polynomialDerivativeWord, zero_add, show wordExponent w = d from wordFor_exponent d] at hz
  have hfactor : (wordFactor w 0 : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (wordFactor_pos w 0))
  exact (mul_eq_zero.mp hz).resolve_right hfactor

#print axioms polynomialGerm_coeff_eq_zero_of_origin_power

end

end MumfordUpstream.CubicAnalyticJets
