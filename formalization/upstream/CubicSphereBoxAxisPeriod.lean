import MumfordUpstream.CubicSphereBoxAxisJacobian
import MumfordUpstream.CubicSphereBoxAxisResidue
import MumfordUpstream.CubicSphereBoxAxisSafety

/-! The period of the normalized pole on the sphere over the actual
axis contour. Radial Cauchy integration removes the higher terms. -/

namespace MumfordUpstream.CubicFacetPoleResidues

open Complex MeasureTheory Metric Polynomial Set Topology
open Mumford.Cubic MumfordUpstream.CubicAnalyticJets MumfordUpstream.CubicWeightedPoleChart
open scoped ContDiff

noncomputable section
set_option maxHeartbeats 3500000

private abbrev Box := Fin 5 → ℝ

def axisSpherePoleCoefficient (F N : MvPolynomial NewtonVariable ℂ) (κ : ℂ) (η ρ : ℝ)
    (q : ℝ → ℂ) (u : ℝ → ℂ × ℂ → ℂ) (x : Box) : ℂ :=
  let b := axisSphereAngularCoordinates η ρ q x
  let y := axisSphereRaw κ η ρ q u x
  (latitudeSpeed (x 3) : ℂ) *
    (deriv q (x 1) * (boxCircleSpeed^2 * b 2 * u (x 1) (b 4,b 2) / (κ*b 1))) *
    ((boxCircleSpeed*b 0) * (b 0^6 * MvPolynomial.eval y N / (MvPolynomial.eval y F)^2))

private theorem axisLongitude (η ρ : ℝ) (q : ℝ → ℂ) (x : Box) :
    axisSphereAngularCoordinates η ρ q x 4 = sphereBoxCircle (ρ*Real.sin (Real.pi*x 3)) (x 4) := by
  change (↑(ρ * Real.sin (Real.pi*x 3)) : ℂ) * sphereBoxCircle 1 (x 4) = _
  simp [sphereBoxCircle,circleMap_zero]

private theorem axisSphereHeightIntegral : (∫ t in (0 : ℝ)..1, latitudeSpeed t) = -2 := by
  have hD (t : ℝ) : HasDerivAt (fun x : ℝ => Real.cos (Real.pi*x)) (latitudeSpeed t) t := by
    have h := (Real.hasDerivAt_cos (Real.pi*t)).scomp t ((hasDerivAt_id t).const_mul Real.pi)
    convert h using 1
    · rfl
    · simp [latitudeSpeed]
  have hC : Continuous latitudeSpeed :=
    (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) (hC.intervalIntegrable _ _)]
  norm_num

private theorem axisSphere_transverseAngular (κ a b : ℂ) (hκ : κ ≠ 0) {R ρ : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R) (q z : ℝ → ℂ) (hq : ∀ t, q t ≠ 0) (hz : ∀ t, z t ≠ 0)
    (u : ℝ → ℂ × ℂ → ℂ) (ψ : ℂ[X])
    (hU : ∀ t, AnalyticOnNhd ℂ (u t) (ball 0 R ×ˢ ball 0 R)) (h₀ : ∀ t, u t (0,0) = z t)
    (hEq : ∀ t p, p ∈ ball 0 R ×ˢ ball 0 R → (u t p)^2 = (z t)^2 + p.2 - ψ.eval p.1)
    (h t : ℝ) (hh : h ∈ Icc (0 : ℝ) 1) :
    (∫ v in (0 : ℝ)..1, ∫ l in (0 : ℝ)..1,
      let e := sphereBoxCircle ρ v
      let r := sphereBoxCircle (ρ*Real.sin (Real.pi*h)) l
      (latitudeSpeed h : ℂ) * deriv q t *
        (boxCircleSpeed^2 * (a*q t+b*r) * u t (r,e) / (κ*q t*e))) =
      (latitudeSpeed h : ℂ) * (boxCircleSpeed^2 * (a/(κ*2))) * (deriv q t / z t) := by
  rcases eq_or_lt_of_le hh.1 with h'|hp
  · subst h
    simp [latitudeSpeed]
  rcases eq_or_lt_of_le hh.2 with h'|hm
  · subst h
    simp [latitudeSpeed]
  let d := ρ*Real.sin (Real.pi*h)
  have hd : 0 < d := mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hp)
    (by simpa only [mul_one] using mul_lt_mul_of_pos_left hm Real.pi_pos))
  have hdρ : d ≤ ρ := by
    dsimp [d]
    nlinarith [mul_le_mul_of_nonneg_left (Real.sin_le_one (Real.pi*h)) hρ.le]
  let B (e r : ℂ) := (a*q t+b*r) * u t (r,e) / (κ*q t*e^2*r)
  let K := (latitudeSpeed h : ℂ) * deriv q t
  have hI (v l : ℝ) :
      let e := sphereBoxCircle ρ v
      let r := sphereBoxCircle d l
      K * (boxCircleSpeed^2 * (a*q t+b*r) * u t (r,e) / (κ*q t*e)) =
        (K * (boxCircleSpeed*e)) * ((boxCircleSpeed*r)*B e r) := by
    let e := sphereBoxCircle ρ v
    let r := sphereBoxCircle d l
    have he : e ≠ 0 := by simpa [e,sphereBoxCircle,circleMap_eq_center_iff] using hρ.ne'
    have hr : r ≠ 0 := by simpa [r,sphereBoxCircle,circleMap_eq_center_iff] using hd.ne'
    change K * (boxCircleSpeed^2 * (a*q t+b*r) * u t (r,e) / (κ*q t*e)) =
      (K * (boxCircleSpeed*e)) * ((boxCircleSpeed*r)*B e r)
    dsimp only [B]
    field_simp [hκ,hq t,he,hr]
    <;> ring
  change (∫ v in (0 : ℝ)..1, ∫ l in (0 : ℝ)..1,
      K * (boxCircleSpeed^2 * (a*q t+b*sphereBoxCircle d l) *
        u t (sphereBoxCircle d l,sphereBoxCircle ρ v) / (κ*q t*sphereBoxCircle ρ v))) = _
  simp_rw [hI, intervalIntegral.integral_const_mul, sphereBoxCircle_integral]
  have hDouble : (∫ v in (0 : ℝ)..1, (K*(boxCircleSpeed*sphereBoxCircle ρ v)) *
      (∮ r in C(0,d), B (sphereBoxCircle ρ v) r)) =
        K * (∮ e in C(0,ρ), (∮ r in C(0,d), B e r)) := by
    rw [← sphereBoxCircle_integral, ← intervalIntegral.integral_const_mul]
    congr 1
    funext v
    ring
  rw [hDouble,axisSphere_transverse_residue κ a b (q t) (z t) (hq t) (hz t) (u t) ψ
    (hU t) (h₀ t) (hEq t) hρ hd hdρ hρR]
  simp [K,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]

theorem axisSpherePole_iteratedPeriod (F N : MvPolynomial NewtonVariable ℂ)
    (κ a b : ℂ) (hκ : κ ≠ 0) {η ρ R : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (hρR : ρ < R)
    (q z : ℝ → ℂ) (hq : ∀ t, q t ≠ 0) (hz : ∀ t, z t ≠ 0)
    (u : ℝ → ℂ × ℂ → ℂ) (ψ : ℂ[X])
    (hU : ∀ t, AnalyticOnNhd ℂ (u t) (ball 0 R ×ˢ ball 0 R)) (h₀ : ∀ t, u t (0,0) = z t)
    (hEq : ∀ t p, p ∈ ball 0 R ×ˢ ball 0 R → (u t p)^2 = (z t)^2 + p.2 - ψ.eval p.1)
    (hF : ∀ d ∈ F.support, 4 ≤ Finsupp.weight firstCompactFacetWeight d)
    (hN : ∀ d ∈ N.support, 1 ≤ Finsupp.weight firstCompactFacetWeight d)
    (hFaceN : MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 1 N =
      MvPolynomial.C a * MvPolynomial.X .q + MvPolynomial.C b * MvPolynomial.X .r)
    (hFaceF : ∀ (t : ℝ) (v : ℂ) (_ : v ∈ sphere 0 ρ) (w : ℂ × ℝ) (_ : w ∈ facetSphere),
      MvPolynomial.eval (axisSpherePoint κ ρ q u t v w)
        (MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 4 F) = v)
    (hDisk : ∀ (t : ℝ) (v : ℂ) (_ : v ∈ sphere 0 ρ) (w : ℂ × ℝ) (_ : w ∈ facetSphere)
        (s : ℂ) (_ : s ∈ closedBall 0 η) (_ : s ≠ 0),
      MvPolynomial.eval (fun i => s^firstCompactFacetWeight i * axisSpherePoint κ ρ q u t v w i) F ≠ 0) :
    (∫ h in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ∫ l in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
      axisSpherePoleCoefficient F N κ η ρ q u ![s,t,v,h,l]) =
      boxCircleSpeed * ((-2 : ℂ) * ((boxCircleSpeed^2 * (a/(κ*2))) * (∫ t in (0 : ℝ)..1, deriv q t / z t))) := by
  have hRadius (h t v l : ℝ) :
      (∫ s in (0 : ℝ)..1, axisSpherePoleCoefficient F N κ η ρ q u ![s,t,v,h,l]) =
        boxCircleSpeed * (let e := sphereBoxCircle ρ v
          let r := sphereBoxCircle (ρ*Real.sin (Real.pi*h)) l
          (latitudeSpeed h : ℂ) * deriv q t *
            (boxCircleSpeed^2 * (a*q t+b*r) * u t (r,e) / (κ*q t*e))) := by
    let e := sphereBoxCircle ρ v
    let w := sphereBoxPole h l
    let r := sphereBoxCircle (ρ*Real.sin (Real.pi*h)) l
    let x := axisSpherePoint κ ρ q u t e w
    have he : e ≠ 0 := by simpa [e,sphereBoxCircle,circleMap_eq_center_iff] using hρ.ne'
    have he' : e ∈ sphere (0 : ℂ) ρ := circleMap_mem_sphere 0 hρ.le _
    have hw : w ∈ facetSphere := sphereBoxPole_mem_facetSphere h l
    have hr : r = (ρ : ℂ)*w.1 := (axisLongitude η ρ q ![0,t,v,h,l]).symm.trans
      (axisSphereAngular_secondAxis η ρ q ![0,t,v,h,l])
    have hF' := hFaceF t e he' w hw
    have hN' : MvPolynomial.eval x (MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 1 N) =
        a*q t+b*r := by
      rw [hFaceN]
      simp [x,axisSpherePoint,firstFacetCoordinates,hr]
    have hRad := circleIntegral_radial_doublePole F N hF hN x hη (hF'.trans_ne he) (hDisk t e he' w hw)
    rw [hF',hN'] at hRad
    let G (τ : ℂ) := τ^6 * MvPolynomial.eval (fun i => τ^firstCompactFacetWeight i * x i) N /
      (MvPolynomial.eval (fun i => τ^firstCompactFacetWeight i * x i) F)^2
    let K := (latitudeSpeed h : ℂ) *
      (deriv q t * (boxCircleSpeed^2 * e * u t (r,e) / (κ*q t)))
    calc
      _ = K * (∫ s in (0 : ℝ)..1, (boxCircleSpeed*sphereBoxCircle η s)*G (sphereBoxCircle η s)) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro s _
        unfold axisSpherePoleCoefficient K G
        dsimp only
        rw [axisLongitude]
        rfl
      _ = K * (boxCircleSpeed * ((a*q t+b*r)/e^2)) := by
        rw [sphereBoxCircle_integral]
        exact congrArg (fun w : ℂ => K*w) hRad
      _ = _ := by
        dsimp only [K]
        change (latitudeSpeed h : ℂ) * (deriv q t * (boxCircleSpeed^2*e*u t (r,e)/(κ*q t))) *
          (boxCircleSpeed*((a*q t+b*r)/e^2)) =
          boxCircleSpeed * ((latitudeSpeed h : ℂ) * deriv q t *
            (boxCircleSpeed^2*(a*q t+b*r)*u t (r,e)/(κ*q t*e)))
        field_simp [hκ,hq t,he]
        <;> ring
  simp_rw [hRadius, intervalIntegral.integral_const_mul]
  apply congrArg (fun w : ℂ => boxCircleSpeed*w)
  calc
    _ = ∫ h in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        (latitudeSpeed h : ℂ) * (boxCircleSpeed^2 * (a/(κ*2))) * (deriv q t/z t) := by
      apply intervalIntegral.integral_congr
      intro h hh
      rw [uIcc_of_le zero_le_one] at hh
      apply intervalIntegral.integral_congr
      intro t _
      simpa only [intervalIntegral.integral_const_mul] using
        axisSphere_transverseAngular κ a b hκ hρ hρR q z hq hz u ψ hU h₀ hEq h t hh
    _ = _ := by
      simp_rw [intervalIntegral.integral_const_mul]
      let c := (boxCircleSpeed^2 * (a/(κ*2))) * (∫ t in (0 : ℝ)..1, deriv q t/z t)
      have hL : (∫ h in (0 : ℝ)..1, (latitudeSpeed h : ℂ)*c) = (-2 : ℂ)*c := by
        have h := intervalIntegral.integral_smul_const (μ := volume) (a := (0 : ℝ)) (b := 1)
          (f := latitudeSpeed) c
        rw [axisSphereHeightIntegral] at h
        simpa [Complex.real_smul] using h
      calc
        _ = ∫ h in (0 : ℝ)..1, (latitudeSpeed h : ℂ)*c := by
          apply intervalIntegral.integral_congr
          intro h _
          dsimp only [c]
          ring
        _ = _ := hL

#print axioms axisSpherePole_iteratedPeriod

end
end MumfordUpstream.CubicFacetPoleResidues
