import Mumford.CyclicPeriodResidues
import Mumford.CyclicPeriodBranchCharts

/-! The logarithmic-derivative numerators of the actual cyclic equation.
Clearing denominators gives a polynomial criterion for a branch velocity
to be trivial modulo the first eigendifferential and exact forms. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def periodWeight (b : CoverType) (i : IncidenceIndex) : ℂ :=
  (branchExponent b i : ℂ) / (b.coverDegree : ℂ)

theorem periodWeight_ne_zero (b : CoverType) (i : IncidenceIndex) : periodWeight b i ≠ 0 := by
  cases b <;> cases i <;> norm_num [periodWeight,branchExponent,CoverType.coverDegree,CoverType.firstExponent]

theorem periodWeight_add_nat_ne_zero (b : CoverType) (i : IncidenceIndex) (n : ℕ) :
    (n : ℂ) + periodWeight b i ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  have hN : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  cases b <;> cases i <;>
    norm_num [periodWeight,branchExponent,CoverType.coverDegree,CoverType.firstExponent,Complex.div_re] at he <;>
    linarith

theorem periodWeight_sum (b : CoverType) : ∑ i : IncidenceIndex, periodWeight b i = (2:ℂ) := by
  rw [Fintype.sum_sum_type]
  cases b <;> norm_num [periodWeight,branchExponent,CoverType.coverDegree,CoverType.firstExponent]

def periodVelocityPolynomial (b : CoverType) (p : IncidenceIndex → ℂ)
    (v : IncidenceIndex → ℂ) : ℂ[X] :=
  ∑ i : IncidenceIndex, C (periodWeight b i * v i) * markedDivisorComplement p i

def periodLogDerivativePolynomial (b : CoverType) (p : IncidenceIndex → ℂ) : ℂ[X] :=
  periodVelocityPolynomial b p (fun _ => 1)

theorem markedDivisorComplement_eval_other (p : IncidenceIndex → ℂ)
    (i j : IncidenceIndex) (h : i ≠ j) : (markedDivisorComplement p i).eval (p j) = 0 := by
  change evalRingHom (p j) (markedDivisorComplement p i) = 0
  rw [markedDivisorComplement,map_prod]
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ j⟩)
  simp [coe_evalRingHom]

theorem periodVelocityPolynomial_eval_marked (b : CoverType) (p : IncidenceIndex → ℂ)
    (v : IncidenceIndex → ℂ) (i : IncidenceIndex) :
    (periodVelocityPolynomial b p v).eval (p i) =
      periodWeight b i * v i * (markedDivisorComplement p i).eval (p i) := by
  change evalRingHom (p i) (periodVelocityPolynomial b p v) = _
  rw [periodVelocityPolynomial,map_sum,Finset.sum_eq_single i]
  · simp [coe_evalRingHom,eval_mul]
  · intro j _ hji
    simp [coe_evalRingHom,eval_mul,markedDivisorComplement_eval_other p j i hji]
  · simp

theorem periodLogDerivativePolynomial_eval_marked (b : CoverType) (p : IncidenceIndex → ℂ)
    (i : IncidenceIndex) : (periodLogDerivativePolynomial b p).eval (p i) =
      periodWeight b i * (markedDivisorComplement p i).eval (p i) := by
  unfold periodLogDerivativePolynomial
  rw [periodVelocityPolynomial_eval_marked,mul_one]

theorem markedDivisorPolynomial_monic (p : IncidenceIndex → ℂ) : (markedDivisorPolynomial p).Monic := by
  rw [markedDivisorPolynomial_eq_prod]
  exact monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

theorem markedDivisorPolynomial_degree (p : IncidenceIndex → ℂ) : (markedDivisorPolynomial p).natDegree = 8 := by
  rw [markedDivisorPolynomial_eq_prod,natDegree_prod_of_monic Finset.univ _ (fun _ _ => monic_X_sub_C _)]
  simp [IncidenceIndex,Fintype.card_sum]

theorem markedDivisorComplement_degree (p : IncidenceIndex → ℂ) (i : IncidenceIndex) :
    (markedDivisorComplement p i).natDegree = 7 := by
  rw [markedDivisorComplement,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp [Finset.card_erase_of_mem (Finset.mem_univ i),IncidenceIndex,Fintype.card_sum]

theorem markedDivisorComplement_coeff_seven (p : IncidenceIndex → ℂ) (i : IncidenceIndex) :
    (markedDivisorComplement p i).coeff 7 = 1 := by
  rw [← markedDivisorComplement_degree p i,coeff_natDegree]
  exact (monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)).leadingCoeff

theorem periodVelocityPolynomial_degree_le (b : CoverType) (p : IncidenceIndex → ℂ)
    (v : IncidenceIndex → ℂ) : (periodVelocityPolynomial b p v).natDegree ≤ 7 := by
  unfold periodVelocityPolynomial
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (markedDivisorComplement_degree p i).le

theorem periodLogDerivativePolynomial_coeff_seven (b : CoverType) (p : IncidenceIndex → ℂ) :
    (periodLogDerivativePolynomial b p).coeff 7 = 2 := by
  unfold periodLogDerivativePolynomial periodVelocityPolynomial
  simpa only [finsetSum_coeff,coeff_C_mul,markedDivisorComplement_coeff_seven,mul_one] using
    periodWeight_sum b

/-- The actual cleared equation for the primitive `N/(Qy)` when a
branch velocity is trivial modulo the first holomorphic line. -/
def clearedPeriodEquation (b : CoverType) (p : IncidenceIndex → ℂ) (v : IncidenceIndex → ℂ)
    (c : ℂ) (N Q : ℂ[X]) : Prop :=
  (N.derivative * Q - N * Q.derivative) * markedDivisorPolynomial p -
      periodLogDerivativePolynomial b p * N * Q =
    (periodVelocityPolynomial b p v - C c * markedDivisorPolynomial p) * Q^2

#print axioms periodWeight_sum
#print axioms periodVelocityPolynomial_eval_marked
#print axioms periodLogDerivativePolynomial_coeff_seven

end

end Mumford.CyclicPeriodField
