import MumfordUpstream.RelativeNewtonWhitneyCriterion
import MumfordUpstream.NewtonNormalizedDerivativeLimits
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! The total derivative of the parameter equation and its action on
the two directions used by the Whitney secant test. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial Mumford.Cubic
open scoped ContDiff

noncomputable section
set_option maxHeartbeats 2200000

variable {ι : Type*} [Fintype ι]

private abbrev E := ι → ℂ

private def parameterPolynomialAt (P : MvPolynomial ι (Polynomial ℂ)) (x : E (ι := ι)) : Polynomial ℂ :=
  ∑ a ∈ P.support, P.coeff a * Polynomial.C (monomialValue x a)

private theorem parameterPolynomialAt_eval (P : MvPolynomial ι (Polynomial ℂ))
    (x : E (ι := ι)) (b : ℂ) :
    (parameterPolynomialAt P x).eval b = parameterPolynomialEquation P (b,x) := by
  classical
  have hs := congrArg (fun p : MvPolynomial ι (Polynomial ℂ) =>
    eval x (p.map (Polynomial.evalRingHom b))) P.as_sum
  simp only [map_sum,map_monomial,eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)] at hs
  simp only [parameterPolynomialAt,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,monomialValue]
  exact hs.symm

private theorem scalarPolynomial_contDiff (p : Polynomial ℂ) :
    ContDiff ℂ 1 (fun b : ℂ => p.eval b) := by
  rw [show (fun b : ℂ => p.eval b) = (fun b => ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * b ^ k) by
    funext b
    exact p.eval_eq_sum_range b]
  exact ContDiff.sum fun k _ => contDiff_const.mul (contDiff_id.pow k)

theorem parameterPolynomialEquation_contDiff (P : MvPolynomial ι (Polynomial ℂ)) :
    ContDiff ℂ 1 (parameterPolynomialEquation P) := by
  induction P using MvPolynomial.induction_on with
  | C p =>
    rw [show parameterPolynomialEquation (C p : MvPolynomial ι (Polynomial ℂ)) =
        (fun x : ℂ × (ι → ℂ) => p.eval x.1) from
      funext fun x => by simp [parameterPolynomialEquation]]
    exact (scalarPolynomial_contDiff p).comp contDiff_fst
  | add p q hp hq =>
    rw [show parameterPolynomialEquation (p + q) =
        (fun x => parameterPolynomialEquation p x + parameterPolynomialEquation q x) from
      funext fun x => by simp only [parameterPolynomialEquation,map_add]]
    exact hp.add hq
  | mul_X p j hp =>
    have h : ContDiff ℂ 1 (fun z : ℂ × E (ι := ι) => z.2 j) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j).contDiff.comp contDiff_snd
    rw [show parameterPolynomialEquation (p * X j) =
        (fun x => parameterPolynomialEquation p x * x.2 j) from
      funext fun x => by simp only [parameterPolynomialEquation,map_mul,map_X,eval_X]]
    exact hp.mul h

/-- The total derivative of the parameter polynomial in a fibre basis direction. -/
theorem parameterPolynomial_fderiv_fibreCoordinate [DecidableEq ι]
    (P : MvPolynomial ι (Polynomial ℂ)) (z : ℂ × E (ι := ι)) (i : ι) :
    fderiv ℂ (parameterPolynomialEquation P) z (0, Pi.single i 1) =
      eval z.2 (pderiv i (P.map (Polynomial.evalRingHom z.1))) := by
  classical
  let j := ContinuousLinearMap.inr ℂ ℂ (E (ι := ι))
  have hj : HasFDerivAt (fun x : E (ι := ι) => (z.1,x)) j z.2 := by
    simpa only [j, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
      using j.hasFDerivAt.const_add (z.1,0)
  have ht := ((parameterPolynomialEquation_contDiff P).differentiable (by norm_num) z).hasFDerivAt
  have hchain := (ht.comp z.2 hj).fderiv
  obtain ⟨L,hL,hLi⟩ := exists_strictDerivative_eval (P.map (Polynomial.evalRingHom z.1)) z.2
  change fderiv ℂ (fun x => eval x (P.map (Polynomial.evalRingHom z.1))) z.2 = _ at hchain
  rw [hL.hasFDerivAt.fderiv] at hchain
  exact (congrArg (fun f : E (ι := ι) →L[ℂ] ℂ => f (Pi.single i 1)) hchain).symm.trans (hLi i)

/-- The base derivative is the sum with the differentiated scalar coefficients. -/
theorem parameterPolynomial_fderiv_baseCoordinate
    (P : MvPolynomial ι (Polynomial ℂ)) (z : ℂ × E (ι := ι)) :
    fderiv ℂ (parameterPolynomialEquation P) z (1, 0) =
      ∑ a ∈ P.support, (P.coeff a).derivative.eval z.1 * monomialValue z.2 a := by
  classical
  let j := ContinuousLinearMap.inl ℂ ℂ (E (ι := ι))
  have hj : HasFDerivAt (fun b : ℂ => (b,z.2)) j z.1 := by
    simpa only [j, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add]
      using j.hasFDerivAt.const_add (0,z.2)
  have ht := ((parameterPolynomialEquation_contDiff P).differentiable (by norm_num) z).hasFDerivAt
  have hchain := (ht.comp z.1 hj).fderiv
  change fderiv ℂ (fun b => parameterPolynomialEquation P (b,z.2)) z.1 = _ at hchain
  simp_rw [← parameterPolynomialAt_eval] at hchain
  rw [Polynomial.fderiv] at hchain
  have he := congrArg (fun f : ℂ →L[ℂ] ℂ => f 1) hchain
  simp only [ContinuousLinearMap.smulRight_apply,one_apply_eq_self,one_smul,
    ContinuousLinearMap.comp_apply,j,ContinuousLinearMap.inl_apply] at he
  rw [← he,parameterPolynomialAt]
  simp [Polynomial.derivative_mul, Polynomial.eval_finsetSum]

#print axioms parameterPolynomial_fderiv_fibreCoordinate
#print axioms parameterPolynomial_fderiv_baseCoordinate

/-- The derivative on a secant is the sum of its base and fibre parts. -/
theorem parameterPolynomial_fderiv_secant
    (P : MvPolynomial ι (Polynomial ℂ)) (z : ℂ × E (ι := ι)) (b : ℂ) :
    fderiv ℂ (parameterPolynomialEquation P) z (z - (b,0)) =
      (z.1 - b) * (∑ a ∈ P.support, (P.coeff a).derivative.eval z.1 * monomialValue z.2 a) +
      ∑ i, z.2 i * eval z.2 (pderiv i (P.map (Polynomial.evalRingHom z.1))) := by
  classical
  let L := fderiv ℂ (parameterPolynomialEquation P) z
  have h : z - (b,0) = (z.1 - b) • ((1 : ℂ),(0 : E (ι := ι))) +
      ∑ i, z.2 i • ((0 : ℂ),Pi.single i (1 : ℂ)) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · ext j
      simp [Prod.snd_sum,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
  rw [h,map_add,map_sum,map_smul,parameterPolynomial_fderiv_baseCoordinate]
  simp only [map_smul,smul_eq_mul,parameterPolynomial_fderiv_fibreCoordinate]

theorem parameterPolynomial_fibrePartial_le_derivativeNorm
    (P : MvPolynomial ι (Polynomial ℂ)) (z : ℂ × E (ι := ι)) (i : ι) :
    ‖eval z.2 (pderiv i (P.map (Polynomial.evalRingHom z.1)))‖ ≤
      ‖fderiv ℂ (parameterPolynomialEquation P) z‖ := by
  classical
  let L := fderiv ℂ (parameterPolynomialEquation P) z
  let v : ℂ × E (ι := ι) := (0,Pi.single i 1)
  have hv : ‖v‖ ≤ 1 := by
    rw [Prod.norm_def,max_le_iff]
    refine ⟨by simp [v],(pi_norm_le_iff_of_nonneg (by norm_num)).2 ?_⟩
    intro j
    by_cases h : j = i <;> simp [v,Pi.single_apply,h]
  rw [← parameterPolynomial_fderiv_fibreCoordinate P z i]
  calc
    ‖L v‖ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
    _ ≤ ‖L‖ := mul_le_of_le_one_right (norm_nonneg _) hv

#print axioms parameterPolynomial_fderiv_secant
#print axioms parameterPolynomial_fibrePartial_le_derivativeNorm

end
end MumfordUpstream.CubicAmbientTopology
