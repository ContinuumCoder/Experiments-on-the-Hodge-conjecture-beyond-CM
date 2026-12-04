import MumfordUpstream.CubicAnalyticCharts

/-! # Differential of a simple pole in the two analytic point quotients -/

namespace MumfordUpstream.CubicAnalyticJets

open MvPolynomial
open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

abbrev analyticPointIdeal : Ideal (OriginGerm 5) :=
  Ideal.span {coordinate 5 (Fin.last 4)} ⊔ (originIdeal 5) ^ 2

/-- At the first compact witness point, the covering direction is the
only contribution of the quadratic part. -/
theorem chartEquation0_derivative_mem_pointIdeal (i : Fin 5) :
    derivativeGerm i chartEquation0 ∈ analyticPointIdeal := by
  rw [chartEquation0, derivativeGerm_polynomial, polynomialGerm_mem_analyticPointIdeal]
  constructor
  · fin_cases i <;> norm_num [Mumford.Cubic.normalizedLocalChart0, Mumford.Cubic.localChartEquation0,
      Mumford.Cubic.scaledCubicEquation, pderiv_C_mul, Mumford.Cubic.pderiv_ofNat, smul_eq_mul, map_ofNat]
  · intro j
    fin_cases i <;> fin_cases j <;> norm_num [Mumford.Cubic.normalizedLocalChart0,
      Mumford.Cubic.localChartEquation0, Mumford.Cubic.scaledCubicEquation, pderiv_C_mul,
      Mumford.Cubic.pderiv_ofNat, smul_eq_mul, map_ofNat]

/-- At the second compact witness point, the four residual directions
also have zero first derivative on all five partials of the equation. -/
theorem chartEquation1_derivative_mem_pointIdeal (i : Fin 5) :
    derivativeGerm i chartEquation1 ∈ analyticPointIdeal := by
  rw [chartEquation1, derivativeGerm_polynomial, polynomialGerm_mem_analyticPointIdeal]
  constructor
  · fin_cases i <;> norm_num [Mumford.Cubic.normalizedLocalChart1, Mumford.Cubic.localChartEquation1,
      Mumford.Cubic.scaledCubicEquation, pderiv_C_mul, Mumford.Cubic.pderiv_ofNat, smul_eq_mul, map_ofNat]
  · intro j
    fin_cases i <;> fin_cases j <;> norm_num [Mumford.Cubic.normalizedLocalChart1,
      Mumford.Cubic.localChartEquation1, Mumford.Cubic.scaledCubicEquation, pderiv_C_mul,
      Mumford.Cubic.pderiv_ofNat, smul_eq_mul, map_ofNat]

/-- The derivative of a genuine simple pole kills the four point jets
when the corresponding first derivative of the divisor equation does. -/
theorem simplePoleDerivative_zero_jet {f : OriginGerm 5} (hf : f ≠ 0) (hsing : f ∈ (originIdeal 5) ^ 2)
    (i : Fin 5) (hdf : derivativeGerm i f ∈ analyticPointIdeal) (a : OriginGerm 5) :
    ∃ p : doublePoleSpace f,
      p.val = meromorphicDerivative i (germToMeromorphic a / germToMeromorphic f) ∧ doublePoleJet hf p = 0 := by
  let n := f * derivativeGerm i a - derivativeGerm i f * a
  have hv : n ∈ analyticPointIdeal := by
    apply Ideal.sub_mem
    · exact (le_sup_right : (originIdeal 5) ^ 2 ≤ analyticPointIdeal)
        (((originIdeal 5) ^ 2).mul_mem_right _ hsing)
    · exact analyticPointIdeal.mul_mem_right _ hdf
  refine ⟨numeratorToDoublePole hf ⟨n, ((mem_analyticPointIdeal_iff n).mp hv).1⟩, ?_, ?_⟩
  · exact (derivative_simplePole i a f hf).symm
  · exact (doublePoleJet_eq_zero_iff hf _).mpr hv

#print axioms chartEquation0_derivative_mem_pointIdeal
#print axioms chartEquation1_derivative_mem_pointIdeal
#print axioms simplePoleDerivative_zero_jet

end

end MumfordUpstream.CubicAnalyticJets
