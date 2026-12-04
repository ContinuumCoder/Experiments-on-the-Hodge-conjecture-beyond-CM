import MumfordUpstream.CubicSphereBoxParameters
import MumfordUpstream.CubicFacetSpherePeriod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Evaluate the scalar latitude coefficient using the actual normalized
unit-box angular parameters. The collapsed caps contribute zero. -/

namespace MumfordUpstream.CubicFacetPoleResidues

open Complex MeasureTheory Metric Polynomial Set

noncomputable section

/-- Angular speed for one positively oriented traverse of a circle. -/
def boxCircleSpeed : ℂ := 2 * (Real.pi : ℂ) * Complex.I

theorem sphereBoxCircle_hasDerivAt (ρ t : ℝ) :
    HasDerivAt (sphereBoxCircle ρ) (boxCircleSpeed * sphereBoxCircle ρ t) t := by
  have h := (hasDerivAt_circleMap 0 ρ (2 * Real.pi * t)).scomp t
    ((hasDerivAt_id t).const_mul (2 * Real.pi))
  convert h using 1
  · rfl
  · simp [boxCircleSpeed, sphereBoxCircle, Complex.real_smul, mul_assoc, mul_comm, mul_left_comm]

/-- The circle integral on the plane is integration of its actual
parametrization on the unit interval. -/
theorem sphereBoxCircle_integral (ρ : ℝ) (f : ℂ → ℂ) :
    (∫ t in (0 : ℝ)..1, (boxCircleSpeed * sphereBoxCircle ρ t) * f (sphereBoxCircle ρ t)) =
      ∮ z in C(0,ρ), f z := by
  let F (t : ℝ) := deriv (circleMap 0 ρ) t • f (circleMap 0 ρ t)
  have hh := intervalIntegral.smul_integral_comp_mul_left F
    (a := (0 : ℝ)) (b := 1) (2 * Real.pi)
  calc
    _ = (2 * Real.pi) • ∫ t in (0 : ℝ)..1, F ((2 * Real.pi)*t) := by
      rw [← intervalIntegral.integral_smul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp [F]
      rw [deriv_circleMap]
      simp [boxCircleSpeed, sphereBoxCircle, Complex.real_smul, smul_eq_mul, mul_assoc, mul_comm,
        mul_left_comm]
    _ = _ := by simpa [circleIntegral, F] using hh

/-- Derivative of the sphere height in normalized latitude. -/
def latitudeSpeed (t : ℝ) : ℝ := -(Real.pi * Real.sin (Real.pi*t))

private theorem integral_latitudeSpeed : (∫ t in (0 : ℝ)..1, latitudeSpeed t) = -2 := by
  have hD (t : ℝ) :
      HasDerivAt (fun x : ℝ => Real.cos (Real.pi*x)) (latitudeSpeed t) t := by
    have h := (Real.hasDerivAt_cos (Real.pi*t)).scomp t ((hasDerivAt_id t).const_mul Real.pi)
    convert h using 1
    · rfl
    · simp [latitudeSpeed]
  have hC : Continuous latitudeSpeed :=
    (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hD t) (hC.intervalIntegrable _ _)]
  norm_num

private theorem intervalIntegral_one_mul_ofReal (f : ℝ → ℝ) (c : ℂ) :
    (∫ t in (0 : ℝ)..1, (f t : ℂ) * c) = (↑(∫ t in (0 : ℝ)..1, f t) : ℂ) * c := by
  have h := intervalIntegral.integral_smul_const (μ := volume) (a := (0 : ℝ)) (b := 1) (f := f) c
  simpa [Complex.real_smul] using h

/-- The oriented latitude integral of the three contour integrals.
For an interior latitude the longitude circle has radius
`ρ sin (π t)`, and either collapsed latitude makes the outer speed zero. -/
theorem facetSphere_latitude_scalarPeriod (κ δ a b c : ℂ) (φ ψ : ℂ[X])
    (hκ : κ ≠ 0) (u : ℂ × ℂ × ℂ → ℂ) {R ρ : ℝ}
    (hu : AnalyticOnNhd ℂ u (facetRootDomain R))
    (hE : ∀ x ∈ facetRootDomain R,
      (u x)^2 = x.2.2 - φ.eval x.1 - ψ.eval x.2.1 - δ ∧ u x ≠ 0)
    (hρ : 0 < ρ) (hρR : ρ < R) :
    (∫ t in (0 : ℝ)..1, (latitudeSpeed t : ℂ) *
      (∮ q in C(0,ρ), (∮ v in C(0,ρ), (∮ r in C(0,ρ * Real.sin (Real.pi*t)),
        (a*q+b*r+c) * u (q,r,v) / (κ*q*v^2*r))))) =
      -2 * (boxCircleSpeed^3 * (c / (κ * (2 * u (0,0,0))))) := by
  let k : ℂ := boxCircleSpeed^3 * (c / (κ * (2 * u (0,0,0))))
  calc
    _ = ∫ t in (0 : ℝ)..1, (latitudeSpeed t : ℂ) * k := by
      apply intervalIntegral.integral_congr
      intro t ht
      have hT : t ∈ Icc (0 : ℝ) 1 := by
        simpa only [uIcc_of_le zero_le_one] using ht
      rcases hT.1.eq_or_lt with rfl | ht₀
      · simp [latitudeSpeed]
      rcases hT.2.eq_or_lt with rfl | ht₁
      · simp [latitudeSpeed]
      have hs : 0 < Real.sin (Real.pi*t) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht₀) (by
          simpa only [mul_one] using mul_lt_mul_of_pos_left ht₁ Real.pi_pos)
      dsimp only
      rw [facetSphere_latitude_period κ δ a b c φ ψ hκ u hu hE hρ (mul_pos hρ hs)
        (mul_le_of_le_one_right hρ.le (Real.sin_le_one _)) hρR]
      rfl
    _ = _ := by
      rw [intervalIntegral_one_mul_ofReal, integral_latitudeSpeed]
      norm_num [k]

#print axioms sphereBoxCircle_integral
#print axioms facetSphere_latitude_scalarPeriod

end
end MumfordUpstream.CubicFacetPoleResidues
