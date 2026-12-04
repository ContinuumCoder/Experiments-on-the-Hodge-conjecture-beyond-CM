import Mumford.CyclicPeriodPrimitivePoles
import Mumford.CyclicPeriodConfigurationTangent

/-! At infinity, the sum of the logarithmic weights is two. The only
possible polynomial primitives for a trivial infinitesimal period thus
come from the infinitesimal projective action. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem primitive_numerator_degree_le (b : CoverType) (p : IncidenceIndex → ℂ)
    (v : IncidenceIndex → ℂ) (c : ℂ) (N : ℂ[X]) (hEq : clearedPeriodEquation b p v c N 1) :
    N.natDegree ≤ 2 := by
  by_contra hContra
  have hN : 2 < N.natDegree := Nat.lt_of_not_ge hContra
  let D := markedDivisorPolynomial p
  let L := periodLogDerivativePolynomial b p
  let V := periodVelocityPolynomial b p v
  have hD : D.natDegree = 8 := markedDivisorPolynomial_degree p
  have hDMonic : D.Monic := markedDivisorPolynomial_monic p
  have hL₇ : L.coeff 7 = 2 := periodLogDerivativePolynomial_coeff_seven b p
  have hL : L.natDegree = 7 := by
    have hb : L.natDegree ≤ 7 := periodVelocityPolynomial_degree_le b p (fun _ => 1)
    exact le_antisymm hb (le_natDegree_of_ne_zero (by rw [hL₇]; norm_num))
  have hV : V.natDegree ≤ 7 := periodVelocityPolynomial_degree_le b p v
  have hC : (C c * D).natDegree ≤ 8 := (natDegree_C_mul_le _ _).trans hD.le
  have hRight : (V - C c * D).natDegree ≤ 8 := by
    simpa using natDegree_sub_le_of_le (show V.natDegree ≤ 8 from hV.trans (by decide)) hC
  have hEvalRight : (V - C c * D).coeff (N.natDegree+7) = 0 :=
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hRight (by omega))
  have hLeadD : (N.derivative*D).coeff (N.natDegree+7) = N.leadingCoeff * (N.natDegree : ℂ) := by
    have he : N.derivative.natDegree + D.natDegree = N.natDegree+7 := by
      rw [natDegree_derivative,hD]; omega
    rw [← he,coeff_mul_degree_add_degree,leadingCoeff_derivative,hDMonic.leadingCoeff,mul_one]
  have hLeadL : (L*N).coeff (N.natDegree+7) = 2 * N.leadingCoeff := by
    have he : L.natDegree + N.natDegree = N.natDegree+7 := by rw [hL,add_comm]
    have hLC : L.leadingCoeff = 2 := by rw [← coeff_natDegree,hL,hL₇]
    rw [←he,coeff_mul_degree_add_degree,hLC]
  have hS : N.derivative*D - L*N = V - C c * D := by simpa [clearedPeriodEquation,D,L,V] using hEq
  have hE := congrArg (fun P : ℂ[X] => P.coeff (N.natDegree+7)) hS
  rw [coeff_sub,hLeadD,hLeadL,hEvalRight] at hE
  have hLC : N.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
    (by intro h; rw [h,natDegree_zero] at hN; omega)
  have hc : (N.natDegree : ℂ)-2 ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    exact (Nat.ne_of_gt hN) (by exact_mod_cast he)
  exact mul_ne_zero hLC hc (by linear_combination hE)

/-- The cleared exactness equation forces the branch velocity to be an
infinitesimal projective transformation of the eight-point configuration. -/
theorem clearedPeriodEquation_velocity_projective (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (v : IncidenceIndex → ℂ) (c : ℂ) (N Q : ℂ[X]) (hQ : Q.Monic)
    (hC : IsCoprime N Q) (hEq : clearedPeriodEquation b p v c N Q) :
    v ∈ LinearMap.range (projectiveTangent p) := by
  rw [clearedPeriodEquation_denominator_eq_one b p hp v c N Q hQ hC hEq] at hEq
  have hN := primitive_numerator_degree_le b p v c N hEq
  have hNeg : -N ∈ degreeLT ℂ 3 := by
    rw [mem_degreeLT]
    exact lt_of_le_of_lt (-N).degree_le_natDegree (by
      rw [natDegree_neg]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hN))
  refine ⟨⟨-N,hNeg⟩,?_⟩
  funext i
  change (-N).eval (p i) = v i
  let D := markedDivisorPolynomial p
  let L := periodLogDerivativePolynomial b p
  let V := periodVelocityPolynomial b p v
  have hS : N.derivative*D - L*N = V - C c * D := by simpa [clearedPeriodEquation,D,L,V] using hEq
  have hD : D.eval (p i) = 0 := by
    dsimp only [D]
    rw [markedDivisorPolynomial_factor p i]
    simp [eval_mul]
  have hL : L.eval (p i) = periodWeight b i * (markedDivisorComplement p i).eval (p i) :=
    periodLogDerivativePolynomial_eval_marked b p i
  have hV : V.eval (p i) = periodWeight b i * v i * (markedDivisorComplement p i).eval (p i) :=
    periodVelocityPolynomial_eval_marked b p v i
  have h := congrArg (Polynomial.eval (p i)) hS
  simp only [eval_sub,eval_mul,hD,hL,hV,mul_zero,zero_sub,sub_zero] at h
  rw [eval_neg,←sub_eq_zero]
  apply (mul_eq_zero.mp (show
    (periodWeight b i * (markedDivisorComplement p i).eval (p i)) * (-N.eval (p i) - v i) = 0 by
      linear_combination h)).resolve_left
  exact mul_ne_zero (periodWeight_ne_zero b i)
    ((markedDivisorDerivative_eval p i) ▸ markedDivisorDerivative_ne_zero p hp i)

/-- After fixing the three branch points of the actual normalized
configuration slice, the same exactness equation has zero velocity. -/
theorem clearedPeriodEquation_velocity_fixed_slice_zero (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (v : IncidenceIndex → ℂ) (c : ℂ) (N Q : ℂ[X]) (hQ : Q.Monic)
    (hC : IsCoprime N Q) (hEq : clearedPeriodEquation b p v c N Q)
    (hFix : ∀ j : Fin 3, v (fixedBranchIndex j) = 0) : v = 0 := by
  obtain ⟨P,rfl⟩ := clearedPeriodEquation_velocity_projective b p hp v c N Q hQ hC hEq
  let e := evaluationCoordinates (p ∘ fixedBranchIndex) (hp.comp fixedBranchIndex_injective)
  have h : e P = 0 := funext hFix
  have hP : P = 0 := e.injective (h.trans (map_zero e).symm)
  rw [hP,map_zero]

#print axioms clearedPeriodEquation_velocity_projective
#print axioms clearedPeriodEquation_velocity_fixed_slice_zero

end

end Mumford.CyclicPeriodField
