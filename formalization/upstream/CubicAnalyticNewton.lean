import Mumford.CubicNewtonFiltration
import MumfordUpstream.CubicAnalyticCharts

/-! # The Newton ideal calculation in the holomorphic local ring

The monomial generators of the Newton filtration are considered in the
analytic local ring, whose coefficients are arbitrary holomorphic germs.
The order-one recurrence has the same ideal as its monomial summand.
-/

namespace MumfordUpstream.CubicAnalyticJets

open MvPolynomial
open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs

noncomputable section

theorem map_polynomialOriginIdeal :
    Ideal.map (polynomialGerm 5).toRingHom (Mumford.Cubic.originIdeal ℂ) = originIdeal 5 := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change polynomialGerm 5 a ∈ originIdeal 5
    rw [mem_originIdeal, polynomialGerm_value, eval_zero, constantCoeff_eq]
    exact (Mumford.Cubic.mem_originIdeal a).mp ha
  · intro a ha
    obtain ⟨g, hg⟩ := exists_sum_coordinates a ha
    rw [hg]
    apply Ideal.sum_mem
    intro j _
    apply Ideal.mul_mem_right
    have hj : (X j : Mumford.Cubic.JetPolynomial ℂ) ∈ Mumford.Cubic.originIdeal ℂ := by
      simp [Mumford.Cubic.mem_originIdeal]
    rw [← show polynomialGerm 5 (X j) = coordinate 5 j from MvPolynomial.aeval_X _ _]
    exact Ideal.mem_map_of_mem (polynomialGerm 5).toRingHom hj

/-- The monomial ideal defined by the shifted Newton weights at a singular chart. -/
def analyticShiftedNewtonIdeal (quarterWeight : ℕ) : Ideal (OriginGerm 5) :=
  Ideal.map (polynomialGerm 5).toRingHom (Mumford.Cubic.shiftedNewtonIdeal ℂ quarterWeight)

theorem analyticShiftedNewtonIdeal_one : analyticShiftedNewtonIdeal 4 = ⊤ := by
  rw [analyticShiftedNewtonIdeal, Mumford.Cubic.shiftedNewtonIdeal_one, Ideal.map_top]

theorem analyticShiftedNewtonIdeal_two : analyticShiftedNewtonIdeal 8 = originIdeal 5 := by
  rw [analyticShiftedNewtonIdeal, Mumford.Cubic.shiftedNewtonIdeal_two, map_polynomialOriginIdeal]

/-- The order-one Newton expression, including derivatives of all analytic numerators. -/
def analyticDoublePoleNewtonIdeal (f : OriginGerm 5) : Ideal (OriginGerm 5) :=
  analyticShiftedNewtonIdeal 8 ⊔ Ideal.span {g | ∃ (a : OriginGerm 5) (i : Fin 5),
    a ∈ analyticShiftedNewtonIdeal 4 ∧ g = f * derivativeGerm i a - derivativeGerm i f * a}

theorem analyticDoublePoleNewtonIdeal_eq_originIdeal {f : OriginGerm 5}
    (hf : f ∈ (originIdeal 5) ^ 2) : analyticDoublePoleNewtonIdeal f = originIdeal 5 := by
  rw [analyticDoublePoleNewtonIdeal, analyticShiftedNewtonIdeal_two]
  apply sup_eq_left.mpr
  rw [Ideal.span_le]
  rintro _ ⟨a, i, _, rfl⟩
  obtain ⟨hf0, hf1⟩ := (mem_originIdeal_sq_iff f).mp hf
  rw [originIdeal_eq_maximalIdeal]
  exact differentialNumerator_mem_maximalIdeal i f a (mem_originIdeal.mp hf0) (hf1 i)

theorem chart0_analyticDoublePoleNewtonIdeal : analyticDoublePoleNewtonIdeal chartEquation0 = originIdeal 5 :=
  analyticDoublePoleNewtonIdeal_eq_originIdeal chartEquation0_singular

theorem chart1_analyticDoublePoleNewtonIdeal : analyticDoublePoleNewtonIdeal chartEquation1 = originIdeal 5 :=
  analyticDoublePoleNewtonIdeal_eq_originIdeal chartEquation1_singular

#print axioms analyticShiftedNewtonIdeal_one
#print axioms chart0_analyticDoublePoleNewtonIdeal
#print axioms chart1_analyticDoublePoleNewtonIdeal

end

end MumfordUpstream.CubicAnalyticJets
