import MumfordUpstream.CubicSphereBoxLatitudeTransition
import MumfordUpstream.CubicSphereBoxTopForm

/-! The full Jacobian of the explicit radial sphere tube, expressed in
Newton coordinates and identified with the actual real cube derivative. -/

namespace MumfordUpstream.CubicFacetPoleResidues

open Complex Filter Matrix Metric Polynomial Set Topology
open Mumford.Cubic
open MumfordUpstream.CubicAnalyticJets MumfordUpstream.CubicWeightedPoleChart

noncomputable section
set_option maxHeartbeats 2000000

/-- Order of the Newton coordinates used by the latitude transition. -/
def sphereBoxNewtonCoordinate : Fin 5 → NewtonVariable := ![.t,.q,.p,.z,.r]

theorem sphereBoxAngular_secondAxis (η ρ : ℝ) (x : Fin 5 → ℝ) :
    sphereBoxAngularCoordinates η ρ x 4 = (ρ : ℂ) * (sphereBoxPole (x 3) (x 4)).1 := by
  change (↑(ρ * Real.sin (Real.pi * x 3)) : ℂ) * sphereBoxCircle 1 (x 4) =
    (ρ : ℂ) * ((Real.sin (Real.pi * x 3) : ℂ) * sphereBoxCircle 1 (x 4))
  push_cast
  ring

private theorem sphereBoxAngular_secondAxis_ne_zero (η ρ : ℝ) (hρ : 0 < ρ)
    (x : Fin 5 → ℝ) (hx : x 3 ∈ Ioo (0 : ℝ) 1) :
    sphereBoxAngularCoordinates η ρ x 4 ≠ 0 := by
  change (↑(ρ * Real.sin (Real.pi * x 3)) : ℂ) * sphereBoxCircle 1 (x 4) ≠ 0
  have hSin : 0 < Real.sin (Real.pi * x 3) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hx.2 Real.pi_pos)
  have hCircle : sphereBoxCircle 1 (x 4) ≠ 0 := by
    simp [sphereBoxCircle, circleMap_eq_center_iff]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (mul_pos hρ hSin))) hCircle

theorem sphereBoxAngular_rootDomain {η ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (x : Fin 5 → ℝ) :
    let y := sphereBoxAngularCoordinates η ρ x
    (y 1,y 4,y 2) ∈ facetRootDomain R := by
  have hρ' (t : ℝ) : ‖sphereBoxCircle ρ t‖ = ρ := by
    simp [sphereBoxCircle, norm_circleMap_zero, abs_of_pos hρ]
  have hr : ‖sphereBoxAngularCoordinates η ρ x 4‖ ≤ ρ := by
    rw [sphereBoxAngular_secondAxis, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    have h := sphereBoxPole_mem_facetSphere (x 3) (x 4)
    change ‖(sphereBoxPole (x 3) (x 4)).1‖^2 + ((sphereBoxPole (x 3) (x 4)).2)^2 = 1 at h
    apply mul_le_of_le_one_right hρ.le
    nlinarith [sq_nonneg ((sphereBoxPole (x 3) (x 4)).2), norm_nonneg (sphereBoxPole (x 3) (x 4)).1]
  exact ⟨mem_ball_zero_iff.mpr ((hρ' (x 1)).trans_lt hρR), mem_ball_zero_iff.mpr (hr.trans_lt hρR),
    mem_ball_zero_iff.mpr ((hρ' (x 2)).trans_lt hρR)⟩

/-- On an interior latitude, the actual sphere tube is the composition
of the angular parameters, the holomorphic latitude chart, and the
weighted radial scaling. -/
theorem sphereBoxRadialRaw_eq_transitions (κ δ : ℂ) (φ ψ : ℂ[X])
    (hκ : κ ≠ 0) {η ρ R : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (hρR : ρ < R)
    (u : ℂ × ℂ × ℂ → ℂ)
    (hU : ∀ y ∈ facetRootDomain R, (u y)^2 = y.2.2 - φ.eval y.1 - ψ.eval y.2.1 - δ)
    (x : Fin 5 → ℝ) (hx : x 3 ∈ Ioo (0 : ℝ) 1) :
    sphereBoxRadialRaw κ hη hρ u x ∘ sphereBoxNewtonCoordinate =
      sphereBoxWeightedTransition (sphereBoxLatitudeTransition κ δ φ ψ u
        (sphereBoxAngularCoordinates η ρ x)) := by
  let v := (sphereBoxParameters hη hρ x).2
  let b := sphereBoxAngularCoordinates η ρ x
  let y := facetSphereTubeCoordinates κ ρ u v
  have hrEq : y.2.2.2 = b 4 := (sphereBoxAngular_secondAxis η ρ x).symm
  have hr : y.2.2.2 ≠ 0 := hrEq.trans_ne (sphereBoxAngular_secondAxis_ne_zero η ρ hρ x hx)
  have hL := facetSphereTubeCoordinates_eq_latitude κ δ φ ψ hκ hρ hρR u hU v hr
  change (y.1,y.2.1) = facetSphereLatitude κ δ φ ψ u (b 1) y.2.2.2 (b 3) (b 2) at hL
  rw [hrEq] at hL
  have hz := congrArg Prod.fst hL
  have hp := congrArg Prod.snd hL
  funext i
  fin_cases i
  · change b 0 ^ 1 * 1 = b 0
    simp
  · change b 0 ^ 1 * b 1 = b 0 ^ 1 * b 1
    rfl
  · change b 0 ^ 2 * y.2.1 = b 0 ^ 2 * (facetSphereLatitude κ δ φ ψ u (b 1) (b 4) (b 3) (b 2)).2
    exact congrArg (fun a : ℂ => b 0 ^ 2 * a) hp
  · change b 0 ^ 2 * y.1 = b 0 ^ 2 * (facetSphereLatitude κ δ φ ψ u (b 1) (b 4) (b 3) (b 2)).1
    exact congrArg (fun a : ℂ => b 0 ^ 2 * a) hz
  · change b 0 ^ 1 * y.2.2.2 = b 0 ^ 1 * b 4
    rw [hrEq]

/-- On every interior latitude, the real differential of the actual
radial sphere cube has the stated determinant of complex columns. -/
theorem sphereBoxRadialRaw_det (κ δ : ℂ) (φ ψ : ℂ[X])
    (hκ : κ ≠ 0) {η ρ R : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (hρR : ρ < R)
    (u : ℂ × ℂ × ℂ → ℂ) (hA : AnalyticOnNhd ℂ u (facetRootDomain R))
    (hU : ∀ y ∈ facetRootDomain R, (u y)^2 = y.2.2 - φ.eval y.1 - ψ.eval y.2.1 - δ)
    (x : Fin 5 → ℝ) (hx : x 3 ∈ Ioo (0 : ℝ) 1) :
    let b := sphereBoxAngularCoordinates η ρ x
    let f (x : Fin 5 → ℝ) := sphereBoxRadialRaw κ hη hρ u x ∘ sphereBoxNewtonCoordinate
    (Matrix.of (fun i j => fderiv ℝ f x (Pi.single j 1) i)).det =
      b 0 ^ 6 * (u (b 1,b 4,b 2) / (κ*b 1*b 4)) *
        ((boxCircleSpeed * b 0) * (boxCircleSpeed * b 1) * (boxCircleSpeed * b 2) *
          (latitudeSpeed (x 3) : ℂ) * (boxCircleSpeed * b 4)) := by
  let g := sphereBoxAngularCoordinates η ρ
  let h := sphereBoxLatitudeTransition κ δ φ ψ u
  let k := sphereBoxWeightedTransition
  let f (x : Fin 5 → ℝ) := sphereBoxRadialRaw κ hη hρ u x ∘ sphereBoxNewtonCoordinate
  let b := g x
  have hEvent : f =ᶠ[𝓝 x] k ∘ h ∘ g := by
    have hn : {y : Fin 5 → ℝ | y 3 ∈ Ioo (0 : ℝ) 1} ∈ 𝓝 x :=
      (isOpen_Ioo.preimage (continuous_apply 3)).mem_nhds hx
    filter_upwards [hn] with y hy
    exact sphereBoxRadialRaw_eq_transitions κ δ φ ψ hκ hη hρ hρR u hU y hy
  have hQ : b 1 ≠ 0 := by
    change sphereBoxCircle ρ (x 1) ≠ 0
    simpa [sphereBoxCircle, circleMap_eq_center_iff] using ne_of_gt hρ
  have hqr := mul_ne_zero (mul_ne_zero hκ hQ) (sphereBoxAngular_secondAxis_ne_zero η ρ hρ x hx)
  have hu := hA _ (sphereBoxAngular_rootDomain (η := η) hρ hρR x)
  have hg := ((sphereBoxAngularCoordinates_contDiff η ρ).differentiable (by simp) x).hasFDerivAt
  have hh := (sphereBoxLatitudeTransition_analyticAt κ δ φ ψ u b hqr hu).differentiableAt.hasFDerivAt
  have hk := (sphereBoxWeightedTransition_analyticAt (h b)).differentiableAt.hasFDerivAt
  have hhg := (hh.restrictScalars ℝ).comp x hg
  have hM₁ := fderiv_complexMap_realParameter_matrix hg hh
  have hM₂ := fderiv_complexMap_realParameter_matrix hhg hk
  change (Matrix.of (fun i j => fderiv ℝ f x (Pi.single j 1) i)).det = _
  rw [hEvent.fderiv_eq, hM₂, Matrix.det_mul, sphereBoxWeightedTransition_det,
    ← hhg.fderiv, hM₁, Matrix.det_mul, sphereBoxLatitudeTransition_det κ δ φ ψ u b hqr hu,
    sphereBoxAngularCoordinates_det]
  rw [show h b 0 = b 0 from rfl]
  change b 0 ^ 6 * (u (b 1,b 4,b 2)/(κ*b 1*b 4) *
    ((boxCircleSpeed*b 0)*(boxCircleSpeed*b 1)*(boxCircleSpeed*b 2)*
      (latitudeSpeed (x 3) : ℂ)*(boxCircleSpeed*b 4))) = _
  rw [← mul_assoc]

#print axioms sphereBoxRadialRaw_det

end
end MumfordUpstream.CubicFacetPoleResidues
