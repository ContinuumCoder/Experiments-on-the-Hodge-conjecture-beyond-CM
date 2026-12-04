import MumfordUpstream.CubicSphereBoxJacobian
import MumfordUpstream.CubicSphereBoxNormalizedPeriod
import MumfordUpstream.CubicSphereBoxRadialPeriod
import MumfordUpstream.CubicSphereBoxFubini

/-! The weighted radial residue and the compact sphere residue applied
to one and the same analytic parametrization. -/

namespace MumfordUpstream.CubicFacetPoleResidues

open Complex MeasureTheory Metric Polynomial Set
open Mumford.Cubic
open MumfordUpstream.CubicAnalyticJets MumfordUpstream.CubicWeightedPoleChart
open scoped ContDiff

noncomputable section
set_option maxHeartbeats 2200000

private theorem sphereBoxCrossRadius (η ρ : ℝ) (x : Fin 5 → ℝ) :
    sphereBoxAngularCoordinates η ρ x 4 =
      sphereBoxCircle (ρ * Real.sin (Real.pi*x 3)) (x 4) := by
  change (↑(ρ * Real.sin (Real.pi * x 3)) : ℂ) * sphereBoxCircle 1 (x 4) =
    sphereBoxCircle (ρ * Real.sin (Real.pi*x 3)) (x 4)
  simp [sphereBoxCircle, circleMap_zero]

/-- The actual scalar pullback coefficient for a weighted double pole.
The expression cancels the two axis factors and extends through the caps. -/
def sphereBoxDoublePoleCoefficient (F N : MvPolynomial NewtonVariable ℂ) (κ : ℂ) {η ρ : ℝ}
    (hη : 0 < η) (hρ : 0 < ρ) (u : ℂ × ℂ × ℂ → ℂ)
    (x : Fin 5 → ℝ) : ℂ :=
  let y := sphereBoxRadialRaw κ hη hρ u x
  let b := sphereBoxAngularCoordinates η ρ x
  (latitudeSpeed (x 3) : ℂ) * (boxCircleSpeed^3 * b 2 * u (b 1,b 4,b 2)/κ) *
    ((boxCircleSpeed * b 0) * (b 0^6 * MvPolynomial.eval y N / (MvPolynomial.eval y F)^2))

/-- On an interior latitude the actual pulled-back top form's determinant
coefficient reduces to the globally smooth scalar formula. -/
theorem sphereBoxDoublePoleCoefficient_eq_det
    (F N : MvPolynomial NewtonVariable ℂ) (κ δ : ℂ) (φ ψ : ℂ[X])
    (hκ : κ ≠ 0) {η ρ R : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (hρR : ρ < R)
    (u : ℂ × ℂ × ℂ → ℂ) (hu : AnalyticOnNhd ℂ u (facetRootDomain R))
    (hE : ∀ x ∈ facetRootDomain R, (u x)^2 = x.2.2 - φ.eval x.1 - ψ.eval x.2.1 - δ)
    (x : Fin 5 → ℝ) (hx : x 3 ∈ Ioo (0 : ℝ) 1) :
    let f (x : Fin 5 → ℝ) := sphereBoxRadialRaw κ hη hρ u x ∘ sphereBoxNewtonCoordinate
    let y := sphereBoxRadialRaw κ hη hρ u x
    MvPolynomial.eval y N / (MvPolynomial.eval y F)^2 *
      (Matrix.of (fun i j => fderiv ℝ f x (Pi.single j 1) i)).det =
        sphereBoxDoublePoleCoefficient F N κ hη hρ u x := by
  let b := sphereBoxAngularCoordinates η ρ x
  have hq : b 1 ≠ 0 := by
    change sphereBoxCircle ρ (x 1) ≠ 0
    simpa [sphereBoxCircle, circleMap_eq_center_iff] using ne_of_gt hρ
  have hr : b 4 ≠ 0 := by
    rw [show b 4 = _ from sphereBoxCrossRadius η ρ x]
    have hd : 0 < ρ * Real.sin (Real.pi*x 3) :=
      mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1)
        (by simpa only [mul_one] using mul_lt_mul_of_pos_left hx.2 Real.pi_pos))
    simpa [sphereBoxCircle, circleMap_eq_center_iff] using ne_of_gt hd
  dsimp only
  rw [sphereBoxRadialRaw_det κ δ φ ψ hκ hη hρ hρR u hu hE x hx]
  unfold sphereBoxDoublePoleCoefficient
  let Y := sphereBoxRadialRaw κ hη hρ u x
  change MvPolynomial.eval Y N / (MvPolynomial.eval Y F)^2 *
    (b 0^6 * (u (b 1,b 4,b 2)/(κ*b 1*b 4)) *
      ((boxCircleSpeed*b 0)*(boxCircleSpeed*b 1)*(boxCircleSpeed*b 2)*
        (latitudeSpeed (x 3) : ℂ)*(boxCircleSpeed*b 4))) =
    (latitudeSpeed (x 3) : ℂ) * (boxCircleSpeed^3 * b 2 * u (b 1,b 4,b 2)/κ) *
      ((boxCircleSpeed * b 0) * (b 0^6 * MvPolynomial.eval Y N / (MvPolynomial.eval Y F)^2))
  field_simp [hκ,hq,hr]
  <;> ring

private theorem facetPoint_axisCoordinates {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (κ : ℂ) (u : ℂ × ℂ × ℂ → ℂ) (x : Fin 5 → ℝ) :
    let a := facetSphereWeightedCoordinates κ ρ u (sphereBoxParameters hη hρ x).2
    let b := sphereBoxAngularCoordinates η ρ x
    a .q = b 1 ∧ a .r = b 4 ∧ a .t = 1 := by
  refine ⟨rfl,?_,rfl⟩
  exact (sphereBoxAngular_secondAxis η ρ x).symm

/-- Integrate first in the radial variable, and then on the compact
sphere tube. Higher terms of the numerator and the equation contribute
zero to the radial contour on every latitude. -/
theorem sphereBoxDoublePole_iteratedPeriod
    (F N : MvPolynomial NewtonVariable ℂ) (κ δ : ℂ) (φ ψ : ℂ[X])
    (hκ : κ ≠ 0) {η ρ R : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (hρR : ρ < R)
    (u : ℂ × ℂ × ℂ → ℂ) (hu : AnalyticOnNhd ℂ u (facetRootDomain R))
    (hE : ∀ x ∈ facetRootDomain R,
      (u x)^2 = x.2.2 - φ.eval x.1 - ψ.eval x.2.1 - δ ∧ u x ≠ 0)
    (hF : ∀ d ∈ F.support, 4 ≤ Finsupp.weight firstCompactFacetWeight d)
    (hN : ∀ d ∈ N.support, 1 ≤ Finsupp.weight firstCompactFacetWeight d)
    (a b c : ℂ)
    (hFaceN : MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 1 N =
      MvPolynomial.C a * MvPolynomial.X .q + MvPolynomial.C b * MvPolynomial.X .r +
        MvPolynomial.C c * MvPolynomial.X .t)
    (hFaceF : ∀ x : FacetSphereTube ρ,
      MvPolynomial.eval (facetSphereWeightedCoordinates κ ρ u x)
        (MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 4 F) = x.2.1.val)
    (hDisk : ∀ x : FacetSphereTube ρ, ∀ s ∈ closedBall (0 : ℂ) η, s ≠ 0 →
      MvPolynomial.eval (fun i => s^firstCompactFacetWeight i *
        facetSphereWeightedCoordinates κ ρ u x i) F ≠ 0) :
    (∫ h in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ∫ l in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
      sphereBoxDoublePoleCoefficient F N κ hη hρ u ![s,t,v,h,l]) =
      boxCircleSpeed * (-2 * (boxCircleSpeed^3 * (c / (κ * (2 * u (0,0,0)))))) := by
  have hRadius (h t v l : ℝ) :
      (∫ s in (0 : ℝ)..1, sphereBoxDoublePoleCoefficient F N κ hη hρ u ![s,t,v,h,l]) =
        boxCircleSpeed *
          ((latitudeSpeed h : ℂ) *
           (boxCircleSpeed^3 * (a * sphereBoxCircle ρ t +
              b * sphereBoxCircle (ρ * Real.sin (Real.pi*h)) l + c) *
              u (sphereBoxCircle ρ t, sphereBoxCircle (ρ * Real.sin (Real.pi*h)) l, sphereBoxCircle ρ v) /
              (κ * sphereBoxCircle ρ v))) := by
    let x : Fin 5 → ℝ := ![0,t,v,h,l]
    let V := (sphereBoxParameters hη hρ x).2
    let f := facetSphereWeightedCoordinates κ ρ u V
    let q := sphereBoxCircle ρ t
    let e := sphereBoxCircle ρ v
    let r := sphereBoxCircle (ρ * Real.sin (Real.pi*h)) l
    have he : e ≠ 0 := by
      simpa [e, sphereBoxCircle, circleMap_eq_center_iff] using ne_of_gt hρ
    have hF' : MvPolynomial.eval f
        (MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 4 F) = e :=
      hFaceF V
    have hN' : MvPolynomial.eval f
        (MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 1 N) = a*q+b*r+c := by
      obtain ⟨hq,hr,ht⟩ := facetPoint_axisCoordinates hη hρ κ u x
      change f .q = q at hq
      change f .t = 1 at ht
      have hr' : f .r = r := hr.trans (sphereBoxCrossRadius η ρ x)
      rw [hFaceN]
      simp [hq, hr', ht]
    have hRad := circleIntegral_radial_doublePole F N hF hN f hη (hF'.trans_ne he) (hDisk V)
    rw [hF',hN'] at hRad
    let G (τ : ℂ) := τ^6 *
      MvPolynomial.eval (fun i => τ^firstCompactFacetWeight i * f i) N /
      (MvPolynomial.eval (fun i => τ^firstCompactFacetWeight i * f i) F)^2
    let K := (latitudeSpeed h : ℂ) * (boxCircleSpeed^3 * e * u (q,r,e)/κ)
    calc
      _ = K * (∫ s in (0 : ℝ)..1, (boxCircleSpeed * sphereBoxCircle η s) * G (sphereBoxCircle η s)) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro s _
        dsimp only
        unfold sphereBoxDoublePoleCoefficient K G
        dsimp only
        rw [sphereBoxCrossRadius]
        rfl
      _ = K * (boxCircleSpeed * ((a*q+b*r+c)/e^2)) := by
        rw [sphereBoxCircle_integral]
        exact congrArg (fun z : ℂ => K*z) hRad
      _ = _ := by
        change K * (boxCircleSpeed * ((a*q+b*r+c)/e^2)) =
          boxCircleSpeed * ((latitudeSpeed h : ℂ) *
            (boxCircleSpeed^3 * (a*q+b*r+c) * u (q,r,e)/(κ*e)))
        dsimp [K]
        field_simp [hκ,he]
  simp_rw [hRadius, intervalIntegral.integral_const_mul]
  have hNorm := facetSphere_normalized_scalarPeriod κ δ a b c φ ψ hκ u hu hE hρ hρR
  dsimp only at hNorm
  simp_rw [intervalIntegral.integral_const_mul] at hNorm
  exact congrArg (fun z : ℂ => boxCircleSpeed*z) hNorm

#print axioms sphereBoxDoublePoleCoefficient_eq_det
#print axioms sphereBoxDoublePole_iteratedPeriod

private theorem continuous_spherePolynomialEval (F : MvPolynomial NewtonVariable ℂ) :
    Continuous (fun x : NewtonVariable → ℂ => MvPolynomial.eval x F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using (continuous_const :
      Continuous (fun _ : NewtonVariable → ℂ => c))
  | add f g hf hg => simpa only [map_add, Pi.add_def] using hf.add hg
  | mul_X f i hf =>
    simpa only [map_mul, MvPolynomial.eval_X, Pi.mul_def] using (hf.mul (continuous_apply i))

/-- The cancelled scalar expression is continuous on the entire
parameter cube, including the collapsed latitude faces. -/
theorem sphereBoxDoublePoleCoefficient_continuous
    (F N : MvPolynomial NewtonVariable ℂ) (κ : ℂ) (hκ : κ ≠ 0)
    {η ρ R : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (hρR : ρ < R)
    (u : ℂ × ℂ × ℂ → ℂ) (hu : AnalyticOnNhd ℂ u (facetRootDomain R))
    (hAvoid : ∀ x, MvPolynomial.eval (sphereBoxRadialRaw κ hη hρ u x) F ≠ 0) :
    Continuous (sphereBoxDoublePoleCoefficient F N κ hη hρ u) := by
  let b := sphereBoxAngularCoordinates η ρ
  let y := sphereBoxRadialRaw κ hη hρ u
  have hy : Continuous y := (sphereBoxRadialRaw_contDiff κ hκ hη hρ hρR u hu).continuous
  have hb (i : Fin 5) : Continuous (fun x : Fin 5 → ℝ => b x i) :=
    (continuous_apply i).comp (sphereBoxAngularCoordinates_contDiff η ρ).continuous
  let p (x : Fin 5 → ℝ) := (b x 1,b x 4,b x 2)
  have hp : Continuous p := (hb 1).prodMk ((hb 4).prodMk (hb 2))
  have hU : Continuous (u ∘ p) :=
    continuousOn_univ.mp (hu.continuousOn.comp hp.continuousOn (fun x _ =>
      sphereBoxAngular_rootDomain (η := η) hρ hρR x))
  have hS : Continuous (fun x : Fin 5 → ℝ => (latitudeSpeed (x 3) : ℂ)) :=
    Complex.continuous_ofReal.comp <|
      ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg).comp
        (continuous_apply 3)
  have hN := (continuous_spherePolynomialEval N).comp hy
  have hF := (continuous_spherePolynomialEval F).comp hy
  have hPart : Continuous (fun x : Fin 5 → ℝ => b x 0^6 * MvPolynomial.eval (y x) N /
      (MvPolynomial.eval (y x) F)^2) :=
    (((hb 0).pow 6).mul hN).div (hF.pow 2) (fun x => pow_ne_zero _ (hAvoid x))
  exact (hS.mul (((continuous_const.mul (hb 2)).mul hU).div_const κ)).mul
    ((continuous_const.mul (hb 0)).mul hPart)

/-- The actual five-dimensional box integral equals the iterated
radial and latitude periods and detects the radial first-jet coefficient. -/
theorem sphereBoxDoublePole_period
    (F N : MvPolynomial NewtonVariable ℂ) (κ δ : ℂ) (φ ψ : ℂ[X])
    (hκ : κ ≠ 0) {η ρ R : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (hρR : ρ < R)
    (u : ℂ × ℂ × ℂ → ℂ) (hu : AnalyticOnNhd ℂ u (facetRootDomain R))
    (hE : ∀ x ∈ facetRootDomain R,
      (u x)^2 = x.2.2 - φ.eval x.1 - ψ.eval x.2.1 - δ ∧ u x ≠ 0)
    (hF : ∀ d ∈ F.support, 4 ≤ Finsupp.weight firstCompactFacetWeight d)
    (hN : ∀ d ∈ N.support, 1 ≤ Finsupp.weight firstCompactFacetWeight d)
    (a b c : ℂ)
    (hFaceN : MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 1 N =
      MvPolynomial.C a * MvPolynomial.X .q + MvPolynomial.C b * MvPolynomial.X .r +
        MvPolynomial.C c * MvPolynomial.X .t)
    (hFaceF : ∀ x : FacetSphereTube ρ,
      MvPolynomial.eval (facetSphereWeightedCoordinates κ ρ u x)
        (MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 4 F) = x.2.1.val)
    (hDisk : ∀ x : FacetSphereTube ρ, ∀ s ∈ closedBall (0 : ℂ) η, s ≠ 0 →
      MvPolynomial.eval (fun i => s^firstCompactFacetWeight i *
        facetSphereWeightedCoordinates κ ρ u x i) F ≠ 0) :
    (∫ x in unitBox 5, sphereBoxDoublePoleCoefficient F N κ hη hρ u x) =
      boxCircleSpeed * (-2 * (boxCircleSpeed^3 * (c / (κ * (2 * u (0,0,0)))))) := by
  have hAvoid (x : Fin 5 → ℝ) :
      MvPolynomial.eval (sphereBoxRadialRaw κ hη hρ u x) F ≠ 0 := by
    let p := sphereBoxParameters hη hρ x
    exact hDisk p.2 p.1.val (sphere_subset_closedBall p.1.property) (by
      change sphereBoxCircle η (x 0) ≠ 0
      simpa [sphereBoxCircle, circleMap_eq_center_iff] using ne_of_gt hη)
  rw [unitBoxIntegral_nestedSphereRadial _ (sphereBoxDoublePoleCoefficient_continuous
    F N κ hκ hη hρ hρR u hu hAvoid)]
  exact sphereBoxDoublePole_iteratedPeriod F N κ δ φ ψ hκ hη hρ hρR u hu hE hF hN
    a b c hFaceN hFaceF hDisk

#print axioms sphereBoxDoublePole_period

end
end MumfordUpstream.CubicFacetPoleResidues
