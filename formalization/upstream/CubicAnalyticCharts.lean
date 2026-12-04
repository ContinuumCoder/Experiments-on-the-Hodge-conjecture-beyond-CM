import Mumford.CubicReciprocalDerivative
import Mumford.CubicJetComparison
import MumfordUpstream.CubicAnalyticPoleQuotient

/-! # The analytic pole spaces of the two singular charts -/

namespace MumfordUpstream.CubicAnalyticJets

open MvPolynomial
open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs

noncomputable section

def chartEquation0 : OriginGerm 5 := polynomialGerm 5 (Mumford.Cubic.normalizedLocalChart0 ℂ)
def chartEquation1 : OriginGerm 5 := polynomialGerm 5 (Mumford.Cubic.normalizedLocalChart1 ℂ)

private theorem polynomialGerm_originIdeal_sq {p : Mumford.Cubic.JetPolynomial ℂ}
    (hp : p ∈ (Mumford.Cubic.originIdeal ℂ) ^ 2) : polynomialGerm 5 p ∈ (originIdeal 5) ^ 2 := by
  have h : Ideal.map (polynomialGerm 5).toRingHom (Mumford.Cubic.originIdeal ℂ) ≤ originIdeal 5 := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change polynomialGerm 5 a ∈ originIdeal 5
    rw [mem_originIdeal, polynomialGerm_value, eval_zero, constantCoeff_eq]
    exact (Mumford.Cubic.mem_originIdeal a).mp ha
  have hp' := Ideal.mem_map_of_mem (polynomialGerm 5).toRingHom hp
  rw [Ideal.map_pow] at hp'
  exact (pow_le_pow_left' h 2) hp'

theorem chartEquation0_singular : chartEquation0 ∈ (originIdeal 5) ^ 2 :=
  polynomialGerm_originIdeal_sq (((Mumford.Cubic.originIdeal ℂ) ^ 2).mul_mem_left _
    (Mumford.Cubic.localChartEquation0_mem_origin_sq ℂ))

theorem chartEquation1_singular : chartEquation1 ∈ (originIdeal 5) ^ 2 :=
  polynomialGerm_originIdeal_sq (((Mumford.Cubic.originIdeal ℂ) ^ 2).mul_mem_left _
    (Mumford.Cubic.localChartEquation1_mem_origin_sq ℂ))

private theorem polynomialGerm_C_two : polynomialGerm 5 (C (2 : ℂ)) = 2 := by
  have h : algebraMap ℂ (OriginGerm 5) (2 : ℂ) = 2 := map_ofNat _ 2
  simpa only [polynomialGerm, aeval_C] using h

theorem chartEquation0_derivative_z : derivativeGerm (Fin.last 4) chartEquation0 =
    2 * coordinate 5 (Fin.last 4) := by
  rw [chartEquation0, derivativeGerm_polynomial, Mumford.Cubic.normalizedLocalChart0_pderiv_z, map_mul,
    show polynomialGerm 5 (X (Fin.last 4)) = coordinate 5 (Fin.last 4) from MvPolynomial.aeval_X _ _]
  rw [polynomialGerm_C_two]

theorem chartEquation1_derivative_z : derivativeGerm (Fin.last 4) chartEquation1 =
    2 * coordinate 5 (Fin.last 4) := by
  rw [chartEquation1, derivativeGerm_polynomial, Mumford.Cubic.normalizedLocalChart1_pderiv_z, map_mul,
    show polynomialGerm 5 (X (Fin.last 4)) = coordinate 5 (Fin.last 4) from MvPolynomial.aeval_X _ _]
  rw [polynomialGerm_C_two]

private theorem chartEquation_ne_zero {f : OriginGerm 5}
    (hd : derivativeGerm (Fin.last 4) f = 2 * coordinate 5 (Fin.last 4)) : f ≠ 0 := by
  intro hf
  have hzero : derivativeGerm (Fin.last 4) (0 : OriginGerm 5) = 0 := by
    simpa using derivativeGerm_const (Fin.last 4) 0
  rw [hf, hzero] at hd
  have h := congrArg (coordinateDerivative (Fin.last 4)) hd
  have hd0 : coordinateDerivative (Fin.last 4) (0 : OriginGerm 5) = 0 := by
    simpa using coordinateDerivative_const (Fin.last 4) 0
  have hval : valueHom (0 : Coordinates 5) (2 : OriginGerm 5) = 2 := map_ofNat _ 2
  simp only [hd0, coordinateDerivative_mul, hval, coordinate_value, coordinateDerivative_coordinate,
    ite_eq_left, mul_one, zero_mul, add_zero] at h
  norm_num at h

theorem chartEquation0_ne_zero : chartEquation0 ≠ 0 := chartEquation_ne_zero chartEquation0_derivative_z
theorem chartEquation1_ne_zero : chartEquation1 ≠ 0 := chartEquation_ne_zero chartEquation1_derivative_z

theorem chart0_coveringPole_eq_half_derivative :
    germToMeromorphic (coordinate 5 (Fin.last 4)) / germToMeromorphic chartEquation0 ^ 2 =
      (-1 / 2) * meromorphicDerivative (Fin.last 4) (germToMeromorphic chartEquation0)⁻¹ :=
  coveringPole_eq_half_derivative chartEquation0_ne_zero chartEquation0_derivative_z

theorem chart1_coveringPole_eq_half_derivative :
    germToMeromorphic (coordinate 5 (Fin.last 4)) / germToMeromorphic chartEquation1 ^ 2 =
      (-1 / 2) * meromorphicDerivative (Fin.last 4) (germToMeromorphic chartEquation1)⁻¹ :=
  coveringPole_eq_half_derivative chartEquation1_ne_zero chartEquation1_derivative_z

/-- The numerator is organized by the coefficients of `x,b,f`; the
two local chart equations use the order `b,f,x`. Both keep `h,z` fixed. -/
private def chartCoordinateOrder : Fin 5 ≃ Fin 5 :=
  (Equiv.swap 1 2).trans (Equiv.swap 2 3)

private theorem chartCoordinateOrder_onto_firstFour (j : Fin 4) :
    ∃ k : Fin 4, chartCoordinateOrder k.castSucc = j.castSucc := by
  revert j
  decide

private theorem chartCoordinateOrder_maps_firstFour (j : Fin 4) :
    ∃ k : Fin 4, chartCoordinateOrder j.castSucc = k.castSucc := by
  revert j
  decide

private theorem eval_origin_rename (p : Mumford.Cubic.JetPolynomial ℂ) :
    eval (0 : Coordinates 5) (rename chartCoordinateOrder p) = eval (0 : Coordinates 5) p := by
  rw [eval_rename]
  rfl

/-- The global numerator as a holomorphic germ in the same local coordinates
as the translated equation. -/
def analyticNumerator (N : Mumford.Cubic.OddNumerator ℂ) (h x b f : ℂ) : OriginGerm 5 :=
  polynomialGerm 5 (rename chartCoordinateOrder (N.translatedPolynomial h x b f))

theorem analyticNumerator_germ (N : Mumford.Cubic.OddNumerator ℂ) (h x b f : ℂ) :
    (analyticNumerator N h x b f).val = ((fun t : Coordinates 5 =>
      (N.numerator (x + t 3) (b + t 1) (f + t 2)).eval (h + t 0)) : Filter.Germ (nhds (0 : Coordinates 5)) ℂ) := by
  rw [analyticNumerator, polynomialGerm_germ]
  apply congrArg (fun g : Coordinates 5 → ℂ => (g : Filter.Germ (nhds (0 : Coordinates 5)) ℂ))
  funext t
  rw [eval_rename]
  have h₀ : chartCoordinateOrder (0 : Fin 5) = 0 := by decide
  have h₁ : chartCoordinateOrder (1 : Fin 5) = 3 := by decide
  have h₂ : chartCoordinateOrder (2 : Fin 5) = 1 := by decide
  have h₃ : chartCoordinateOrder (3 : Fin 5) = 2 := by decide
  simp [Mumford.Cubic.OddNumerator.translatedPolynomial, Mumford.Cubic.OddNumerator.numerator,
    Mumford.Cubic.OddNumerator.A, Mumford.Cubic.OddNumerator.B, Mumford.Cubic.OddNumerator.C,
    Mumford.Cubic.OddNumerator.D, h₀, h₁, h₂, h₃]

theorem analyticNumerator_mem_pointIdeal_iff (N : Mumford.Cubic.OddNumerator ℂ) (h x b f : ℂ) :
    analyticNumerator N h x b f ∈ (Ideal.span {coordinate 5 (Fin.last 4)} ⊔ (originIdeal 5) ^ 2) ↔
      N.firstJet h x b f = 0 := by
  rw [analyticNumerator, polynomialGerm_mem_analyticPointIdeal, eval_origin_rename,
    ← N.translatedPolynomial_mem_jetVanishingIdeal, Mumford.Cubic.mem_jetVanishingIdeal_iff]
  have h0 (p : Mumford.Cubic.JetPolynomial ℂ) :
      eval (0 : Coordinates 5) p = 0 ↔ p ∈ Mumford.Cubic.originIdeal ℂ := by
    rw [eval_zero, constantCoeff_eq, Mumford.Cubic.mem_originIdeal]
  rw [h0]
  apply and_congr_right
  intro _
  constructor
  · intro hh j
    obtain ⟨k, hk⟩ := chartCoordinateOrder_maps_firstFour j
    simpa only [← hk, pderiv_rename chartCoordinateOrder.injective, eval_origin_rename] using hh k
  · intro hh j
    obtain ⟨k, hk⟩ := chartCoordinateOrder_onto_firstFour j
    rw [← hk, pderiv_rename chartCoordinateOrder.injective, eval_origin_rename]
    exact hh k

#print axioms chartEquation0_singular
#print axioms chartEquation1_singular
#print axioms chart0_coveringPole_eq_half_derivative
#print axioms chart1_coveringPole_eq_half_derivative
#print axioms analyticNumerator_mem_pointIdeal_iff

end

end MumfordUpstream.CubicAnalyticJets
