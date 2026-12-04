import MumfordUpstream.CubicSphereBoxAngularJacobian

/-! Convert the latitude residue to iterated integrals in the unit-box
parameters, with a formula continuous through both collapsed caps. -/

namespace MumfordUpstream.CubicFacetPoleResidues

open Complex MeasureTheory Metric Polynomial Set

noncomputable section
set_option maxHeartbeats 2000000

private theorem circleIntegrals_normalized_three (ρ d : ℝ) (f : ℂ → ℂ → ℂ → ℂ) :
    (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, ∫ l in (0 : ℝ)..1,
      (boxCircleSpeed * sphereBoxCircle ρ t) *
      (boxCircleSpeed * sphereBoxCircle ρ s) *
      (boxCircleSpeed * sphereBoxCircle d l) *
      f (sphereBoxCircle ρ t) (sphereBoxCircle ρ s) (sphereBoxCircle d l)) =
        (∮ q in C(0,ρ), ∮ v in C(0,ρ), ∮ r in C(0,d), f q v r) := by
  calc
    _ = ∫ t in (0 : ℝ)..1, (boxCircleSpeed * sphereBoxCircle ρ t) *
        (∫ s in (0 : ℝ)..1, (boxCircleSpeed * sphereBoxCircle ρ s) *
          (∫ l in (0 : ℝ)..1, (boxCircleSpeed * sphereBoxCircle d l) *
            f (sphereBoxCircle ρ t) (sphereBoxCircle ρ s) (sphereBoxCircle d l))) := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro l _
      dsimp only
      ring
    _ = _ := by
      let G (q v : ℂ) := ∮ r in C(0,d), f q v r
      have hR (q v : ℂ) :=
        sphereBoxCircle_integral d (fun r => f q v r)
      simp_rw [hR]
      change (∫ t in (0 : ℝ)..1, (boxCircleSpeed * sphereBoxCircle ρ t) *
        (∫ s in (0 : ℝ)..1, (boxCircleSpeed * sphereBoxCircle ρ s) *
          G (sphereBoxCircle ρ t) (sphereBoxCircle ρ s))) = _
      have hV (q : ℂ) := sphereBoxCircle_integral ρ (G q)
      simp_rw [hV]
      exact sphereBoxCircle_integral ρ (fun q => ∮ v in C(0,ρ), G q v)

private theorem sphereBoxCircle_ne_zero {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    sphereBoxCircle ρ t ≠ 0 := by
  simpa [sphereBoxCircle, circleMap_eq_center_iff] using ne_of_gt hρ

/-- Iterated normalized angular integral of the first-facet residue
coefficient. The value detects the radial linear coefficient `c`. -/
theorem facetSphere_normalized_scalarPeriod
    (κ δ a b c : ℂ) (φ ψ : ℂ[X])
    (hκ : κ ≠ 0) (u : ℂ × ℂ × ℂ → ℂ) {R ρ : ℝ}
    (hu : AnalyticOnNhd ℂ u (facetRootDomain R))
    (hE : ∀ x ∈ facetRootDomain R,
      (u x)^2 = x.2.2 - φ.eval x.1 - ψ.eval x.2.1 - δ ∧ u x ≠ 0)
    (hρ : 0 < ρ) (hρR : ρ < R) :
    (∫ h in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, ∫ l in (0 : ℝ)..1,
      let q := sphereBoxCircle ρ t
      let v := sphereBoxCircle ρ s
      let r := sphereBoxCircle (ρ * Real.sin (Real.pi*h)) l
      (latitudeSpeed h : ℂ) * (boxCircleSpeed^3 * (a*q+b*r+c) * u (q,r,v) / (κ*v))) =
      -2 * (boxCircleSpeed^3 * (c / (κ * (2 * u (0,0,0))))) := by
  calc
    _ = ∫ h in (0 : ℝ)..1, (latitudeSpeed h : ℂ) *
        (∮ q in C(0,ρ), (∮ v in C(0,ρ), (∮ r in C(0,ρ * Real.sin (Real.pi*h)),
          (a*q+b*r+c) * u (q,r,v) / (κ*q*v^2*r)))) := by
      apply intervalIntegral.integral_congr
      intro h hh
      have hI : h ∈ Icc (0 : ℝ) 1 := by
        simpa only [uIcc_of_le zero_le_one] using hh
      rcases hI.1.eq_or_lt with rfl | hh₀
      · simp [latitudeSpeed]
      rcases hI.2.eq_or_lt with rfl | hh₁
      · simp [latitudeSpeed]
      have hd : 0 < ρ * Real.sin (Real.pi*h) :=
        mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hh₀)
          (by simpa only [mul_one] using mul_lt_mul_of_pos_left hh₁ Real.pi_pos))
      dsimp only
      rw [← circleIntegrals_normalized_three, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro l _
      dsimp only
      field_simp [hκ, sphereBoxCircle_ne_zero hρ t, sphereBoxCircle_ne_zero hρ s,
        sphereBoxCircle_ne_zero hd l]
    _ = _ := facetSphere_latitude_scalarPeriod κ δ a b c φ ψ hκ u hu hE hρ hρR

#print axioms facetSphere_normalized_scalarPeriod

end
end MumfordUpstream.CubicFacetPoleResidues
