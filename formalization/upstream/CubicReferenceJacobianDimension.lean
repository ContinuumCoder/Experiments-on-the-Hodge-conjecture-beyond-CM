import MumfordUpstream.CubicCornerTaylorGerm
import MumfordUpstream.CubicReferenceJacobianSpan

/-! The eleven generators of the analytic corner Jacobian algebra are
independent, as witnessed by the constant through quartic Taylor coefficients. -/

namespace MumfordUpstream.CubicAnalyticJets

open MvPolynomial

noncomputable section

private abbrev Poly := MvPolynomial (Fin 3) ℂ
private abbrev Exp := Fin 3 →₀ ℕ

private def tripleExp (a b c : ℕ) : Exp := Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

@[simp] private theorem tripleExp_zero (a b c : ℕ) : tripleExp a b c 0 = a := by simp [tripleExp]
@[simp] private theorem tripleExp_one (a b c : ℕ) : tripleExp a b c 1 = b := by simp [tripleExp]
@[simp] private theorem tripleExp_two (a b c : ℕ) : tripleExp a b c 2 = c := by simp [tripleExp]

private theorem single_zero_eq_exp (a : ℕ) : Finsupp.single (0 : Fin 3) a = tripleExp a 0 0 := by simp [tripleExp]
private theorem single_one_eq_exp (a : ℕ) : Finsupp.single (1 : Fin 3) a = tripleExp 0 a 0 := by simp [tripleExp]
private theorem single_two_eq_exp (a : ℕ) : Finsupp.single (2 : Fin 3) a = tripleExp 0 0 a := by simp [tripleExp]

private theorem tripleExp_le (a b c d e f : ℕ) : tripleExp a b c ≤ tripleExp d e f ↔ a ≤ d ∧ b ≤ e ∧ c ≤ f := by
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩
  · rintro ⟨ha, hb, hc⟩ i
    fin_cases i
    · simpa using ha
    · simpa using hb
    · simpa using hc

private theorem tripleExp_tsub (a b c d e f : ℕ) :
    tripleExp a b c - tripleExp d e f = tripleExp (a - d) (b - e) (c - f) := by
  ext i
  fin_cases i <;> simp [tripleExp]

private theorem tripleExp_degree (a b c : ℕ) : (tripleExp a b c).degree = a + b + c := by
  simp [tripleExp, Finsupp.degree_single]

private theorem cornerPolynomial_monomials : cornerPolynomial =
    monomial (tripleExp 1 1 1) 1 + monomial (tripleExp 4 0 0) 1 +
      monomial (tripleExp 0 4 0) 1 + monomial (tripleExp 0 0 4) 1 := by
  unfold cornerPolynomial
  rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial]
  simp [MvPolynomial.X, tripleExp, monomial_mul_monomial]

private theorem corner_pderiv_zero : pderiv 0 cornerPolynomial =
    monomial (tripleExp 0 1 1) 1 + monomial (tripleExp 3 0 0) 4 := by
  rw [cornerPolynomial_monomials]
  norm_num [map_add, pderiv_monomial, single_zero_eq_exp, tripleExp_tsub]

private theorem corner_pderiv_one : pderiv 1 cornerPolynomial =
    monomial (tripleExp 1 0 1) 1 + monomial (tripleExp 0 3 0) 4 := by
  rw [cornerPolynomial_monomials]
  norm_num [map_add, pderiv_monomial, single_one_eq_exp, tripleExp_tsub]

private theorem corner_pderiv_two : pderiv 2 cornerPolynomial =
    monomial (tripleExp 1 1 0) 1 + monomial (tripleExp 0 0 3) 4 := by
  rw [cornerPolynomial_monomials]
  norm_num [map_add, pderiv_monomial, single_two_eq_exp, tripleExp_tsub]

private def candidateExponent : CornerGeneratorIndex → Exp
  | .inl i => if i = 0 then 0 else tripleExp 1 1 1
  | .inr ij => Finsupp.single ij.1 (ij.2.val + 1)

private def exponentTuple (d : Exp) : ℕ × ℕ × ℕ := (d 0, d 1, d 2)

private def candidateTuple : CornerGeneratorIndex → ℕ × ℕ × ℕ
  | .inl i => if i = 0 then (0,0,0) else (1,1,1)
  | .inr (i,j) => if i = 0 then (j.val+1,0,0) else if i = 1 then (0,j.val+1,0) else (0,0,j.val+1)

private theorem exponentTuple_candidate (i : CornerGeneratorIndex) : exponentTuple (candidateExponent i) = candidateTuple i := by
  rcases i with i | ⟨i,j⟩
  · fin_cases i <;> simp [candidateExponent, candidateTuple, exponentTuple]
  · fin_cases i <;> simp [candidateExponent, candidateTuple, exponentTuple]

private theorem candidateTuple_injective : Function.Injective candidateTuple := by decide

private theorem candidateExponent_injective : Function.Injective candidateExponent := by
  intro i j h
  apply candidateTuple_injective
  simpa only [exponentTuple_candidate] using congrArg exponentTuple h

private theorem tripleExp_not_in_candidate {a b c : ℕ} (h : (a,b,c) ∉ Set.range candidateTuple) :
    tripleExp a b c ∉ Set.range candidateExponent := by
  rintro ⟨i, hi⟩
  apply h
  refine ⟨i, ?_⟩
  rw [← exponentTuple_candidate, hi]
  simp [exponentTuple]

private theorem cornerPolynomialMap_candidate (i : CornerGeneratorIndex) (a : ℂ) :
    cornerPolynomialMap (monomial (candidateExponent i) a) = a • cornerGenerator i := by
  rcases i with i | ⟨i, j⟩
  · fin_cases i
    · change cornerPolynomialMap (C a) = a • 1
      rw [← algebraMap_eq, AlgHom.commutes, Algebra.smul_def, mul_one]
    · change cornerPolynomialMap (monomial (tripleExp 1 1 1) a) = a • cornerTriple
      have h : monomial (tripleExp 1 1 1) a = C a * (X 0 * X 1 * X 2) := by
        simp [MvPolynomial.X, tripleExp, C_mul_monomial, monomial_mul_monomial]
      rw [h]
      simp only [map_mul, ← algebraMap_eq, AlgHom.commutes, cornerPolynomialMap_X, Algebra.smul_def, cornerTriple]
  · change cornerPolynomialMap (monomial (Finsupp.single i (j.val+1)) a) =
      a • cornerCoordinate i ^ (j.val+1)
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, cornerPolynomialMap_X, ← algebraMap_eq,
      AlgHom.commutes, Algebra.smul_def]

private def candidateCombination (a : CornerGeneratorIndex → ℂ) : Poly :=
  ∑ i, monomial (candidateExponent i) (a i)

private theorem candidateCombination_coeff (a : CornerGeneratorIndex → ℂ) (i : CornerGeneratorIndex) :
    (candidateCombination a).coeff (candidateExponent i) = a i := by
  rw [candidateCombination, coeff_sum]
  classical
  simp [coeff_monomial, candidateExponent_injective.eq_iff]

private theorem candidateCombination_coeff_zero (a : CornerGeneratorIndex → ℂ) (d : Exp)
    (hd : d ∉ Set.range candidateExponent) : (candidateCombination a).coeff d = 0 := by
  rw [candidateCombination, coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_monomial, ite_eq_right]
  exact fun h => hd ⟨i, h⟩

private def gradientCombination (g : Fin 3 → Poly) : Poly := ∑ i, g i * pderiv i cornerPolynomial

private theorem candidateComparison_of_analyticRelation (a : CornerGeneratorIndex → ℂ)
    (ha : ∑ i, a i • cornerGenerator i = 0) :
    ∃ g : Fin 3 → Poly, ∀ d : Exp, d.degree < 5 →
      (candidateCombination a).coeff d = (gradientCombination g).coeff d := by
  have hzero : cornerPolynomialMap (candidateCombination a) = 0 := by
    simpa only [candidateCombination, map_sum, cornerPolynomialMap_candidate] using ha
  change Ideal.Quotient.mk cornerJacobianIdeal (polynomialGerm 3 (candidateCombination a)) = 0 at hzero
  have hid := Ideal.Quotient.eq_zero_iff_mem.mp hzero
  rw [cornerJacobianIdeal, Ideal.mem_span_range_iff_exists_fun] at hid
  obtain ⟨b, hb⟩ := hid
  choose g hg using fun i => exists_polynomial_mod_origin_power 5 (b i)
  refine ⟨g, fun d hd => ?_⟩
  have hdiff : polynomialGerm 3 (candidateCombination a - gradientCombination g) ∈ originIdeal 3 ^ 5 := by
    rw [map_sub, ← hb]
    simp only [gradientCombination, map_sum, map_mul, ← derivativeGerm_polynomial, ← Finset.sum_sub_distrib,
      ← sub_mul]
    apply Ideal.sum_mem
    intro i _
    rw [mul_comm]
    exact Ideal.mul_mem_left _ _ (hg i)
  have hz := polynomialGerm_coeff_eq_zero_of_origin_power _ _ hdiff d hd
  rwa [coeff_sub, sub_eq_zero] at hz

private theorem corner_gradient_coeff_formula (g : Fin 3 → Poly) (a b c : ℕ) :
    (gradientCombination g).coeff (tripleExp a b c) =
      (if 1 ≤ b ∧ 1 ≤ c then (g 0).coeff (tripleExp a (b-1) (c-1)) else 0) +
      (if 3 ≤ a then (g 0).coeff (tripleExp (a-3) b c) * 4 else 0) +
      (if 1 ≤ a ∧ 1 ≤ c then (g 1).coeff (tripleExp (a-1) b (c-1)) else 0) +
      (if 3 ≤ b then (g 1).coeff (tripleExp a (b-3) c) * 4 else 0) +
      (if 1 ≤ a ∧ 1 ≤ b then (g 2).coeff (tripleExp (a-1) (b-1) c) else 0) +
      (if 3 ≤ c then (g 2).coeff (tripleExp a b (c-3)) * 4 else 0) := by
  simp [gradientCombination, Fin.sum_univ_three, corner_pderiv_zero, corner_pderiv_one, corner_pderiv_two,
    mul_add, coeff_mul_monomial', tripleExp_le, tripleExp_tsub, add_assoc]

private theorem gradient_coeffs_zero (a : CornerGeneratorIndex → ℂ) (g : Fin 3 → Poly)
    (h : ∀ d : Exp, d.degree < 5 → (candidateCombination a).coeff d = (gradientCombination g).coeff d) :
    (g 0).coeff (tripleExp 0 0 0) = 0 ∧ (g 1).coeff (tripleExp 0 0 0) = 0 ∧ (g 2).coeff (tripleExp 0 0 0) = 0 ∧
      (g 0).coeff (tripleExp 1 0 0) = 0 ∧ (g 1).coeff (tripleExp 0 1 0) = 0 ∧ (g 2).coeff (tripleExp 0 0 1) = 0 := by
  have hc (i j k : ℕ) (hd : i+j+k < 5) (hnot : tripleExp i j k ∉ Set.range candidateExponent) :
      (gradientCombination g).coeff (tripleExp i j k) = 0 := by
    rw [← h _ (by simpa [tripleExp_degree] using hd)]
    exact candidateCombination_coeff_zero a _ hnot
  have hp := hc 0 1 1 (by decide) (tripleExp_not_in_candidate (by decide))
  have hq := hc 1 0 1 (by decide) (tripleExp_not_in_candidate (by decide))
  have hr := hc 1 1 0 (by decide) (tripleExp_not_in_candidate (by decide))
  have hpp := hc 4 0 0 (by decide) (tripleExp_not_in_candidate (by decide))
  have hqq := hc 0 4 0 (by decide) (tripleExp_not_in_candidate (by decide))
  have hrr := hc 0 0 4 (by decide) (tripleExp_not_in_candidate (by decide))
  norm_num [corner_gradient_coeff_formula] at hp hq hr hpp hqq hrr
  exact ⟨hp, hq, hr, hpp, hqq, hrr⟩

theorem cornerGenerator_linearIndependent : LinearIndependent ℂ cornerGenerator := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  obtain ⟨g, hg⟩ := candidateComparison_of_analyticRelation a ha
  obtain ⟨hx, hy, hz, hxx, hyy, hzz⟩ := gradient_coeffs_zero a g hg
  have hcoeff (j : CornerGeneratorIndex) (hj : (candidateExponent j).degree < 5) :
      a j = (gradientCombination g).coeff (candidateExponent j) := by
    rw [← candidateCombination_coeff a j]
    exact hg _ hj
  rcases i with i | ⟨i,j⟩
  · fin_cases i
    · have hd : candidateExponent (.inl 0) = tripleExp 0 0 0 := by simp [candidateExponent, tripleExp]
      have h := hcoeff (.inl 0) (by rw [hd, tripleExp_degree]; decide)
      rw [hd] at h
      norm_num [corner_gradient_coeff_formula] at h
      exact h
    · have hd : candidateExponent (.inl 1) = tripleExp 1 1 1 := rfl
      have h := hcoeff (.inl 1) (by rw [hd, tripleExp_degree]; decide)
      rw [hd] at h
      norm_num [corner_gradient_coeff_formula, hxx, hyy, hzz] at h
      exact h
  · have hj : (candidateExponent (.inr (i,j))).degree < 5 := by
      change (Finsupp.single i (j.val + 1)).degree < 5
      rw [Finsupp.degree_single]
      omega
    have h := hcoeff (.inr (i,j)) hj
    change a (.inr (i,j)) = (gradientCombination g).coeff (Finsupp.single i (j.val+1)) at h
    fin_cases i <;> fin_cases j <;>
      norm_num [single_zero_eq_exp, single_one_eq_exp, single_two_eq_exp, corner_gradient_coeff_formula, hx, hy, hz] at h <;>
      exact h

/-- The analytic Jacobian algebra of `pqr+p⁴+q⁴+r⁴` has dimension eleven. -/
theorem cornerJacobian_finrank : Module.finrank ℂ CornerJacobian = 11 := by
  have b := Module.Basis.mk cornerGenerator_linearIndependent (by rw [cornerGenerator_span_eq_top])
  simpa only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod] using Module.finrank_eq_card_basis b

#print axioms cornerGenerator_linearIndependent
#print axioms cornerJacobian_finrank

end

end MumfordUpstream.CubicAnalyticJets
