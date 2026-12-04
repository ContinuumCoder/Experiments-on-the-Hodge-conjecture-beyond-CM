import MumfordUpstream.CubicSphereBoxAxisCube
import MumfordUpstream.CubicSphereBoxAxisRootChange

/-! The actual angular Jacobian with a branch-contour first axis. -/

namespace MumfordUpstream.CubicFacetPoleResidues

open Complex Filter Matrix Metric Polynomial Set Topology
open Mumford.Cubic MumfordUpstream.CubicWeightedPoleChart
open MumfordUpstream.CubicAnalyticJets
open scoped ContDiff

noncomputable section
set_option maxHeartbeats 2100000

private abbrev Box := Fin 5 → ℝ

theorem axisSphereAngular_secondAxis (η ρ : ℝ) (q : ℝ → ℂ) (x : Box) :
    axisSphereAngularCoordinates η ρ q x 4 = (ρ : ℂ) * (sphereBoxPole (x 3) (x 4)).1 :=
  sphereBoxAngular_secondAxis η ρ x

private theorem axisSphereAngular_r_ne_zero (η ρ : ℝ) (q : ℝ → ℂ) (hρ : 0 < ρ)
    (x : Box) (hx : x 3 ∈ Ioo (0 : ℝ) 1) : axisSphereAngularCoordinates η ρ q x 4 ≠ 0 := by
  rw [axisSphereAngular_secondAxis]
  have hSin : 0 < Real.sin (Real.pi * x 3) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos hx.1) (by simpa only [mul_one] using mul_lt_mul_of_pos_left hx.2 Real.pi_pos)
  have hCircle : sphereBoxCircle 1 (x 4) ≠ 0 := by
    simp [sphereBoxCircle,circleMap_eq_center_iff]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne')
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hSin.ne') hCircle)

private theorem axisSphereRaw_eq_latitude (κ δ : ℂ) (φ ψ : ℂ[X])
    (hκ : κ ≠ 0) {η ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (q : ℝ → ℂ) (hq : ∀ t, q t ≠ 0) (u : ℝ → ℂ × ℂ → ℂ)
    (hEq : ∀ t p, p ∈ ball 0 R ×ˢ ball 0 R →
      (u t p)^2 = p.2 - φ.eval (q t) - ψ.eval p.1 - δ)
    (U : ℂ × ℂ × ℂ → ℂ) (x : Box) (hx : x 3 ∈ Ioo (0 : ℝ) 1)
    (hU : let b := axisSphereAngularCoordinates η ρ q x; u (x 1) (b 4,b 2) = U (b 1,b 4,b 2)) :
    axisSphereRaw κ η ρ q u x ∘ sphereBoxNewtonCoordinate =
      sphereBoxWeightedTransition (sphereBoxLatitudeTransition κ δ φ ψ U
        (axisSphereAngularCoordinates η ρ q x)) := by
  let b := axisSphereAngularCoordinates η ρ q x
  let w := sphereBoxPole (x 3) (x 4)
  let y := axisSpherePoint κ ρ q u (x 1) (b 2) w
  have hr : b 4 = (ρ : ℂ)*w.1 := axisSphereAngular_secondAxis η ρ q x
  have hW : w ∈ facetSphere := sphereBoxPole_mem_facetSphere _ _
  have hv : b 2 ∈ sphere (0 : ℂ) ρ := circleMap_mem_sphere 0 hρ.le _
  have hD := axisSphere_transverse_mem hρ hρR hv hW
  have hF : facetEquation κ δ φ ψ (y .z) (y .p) (y .q) (y .r) = b 2 :=
    axisSpherePoint_equation κ δ ρ φ ψ q u (x 1) (b 2) w hκ hρ (hq _) hW (hEq _ _ hD)
  have hr' : y .r = b 4 := hr.symm
  have hq' : y .q = b 1 := rfl
  have hz : y .z = (facetSphereLatitude κ δ φ ψ U (b 1) (b 4) (b 3) (b 2)).1 := by
    change (w.2 : ℂ) * u (x 1) ((ρ : ℂ)*w.1,b 2) = (w.2 : ℂ) * U (b 1,b 4,b 2)
    rw [← hr,hU]
  have hp : y .p = (facetSphereLatitude κ δ φ ψ U (b 1) (b 4) (b 3) (b 2)).2 := by
    change y .p = (b 2 - (b 3 * U (b 1,b 4,b 2))^2 - φ.eval (b 1) - ψ.eval (b 4) - δ) /
      (κ*b 1*b 4)
    change y .z = b 3 * U (b 1,b 4,b 2) at hz
    rw [← hz,← hr',← hq']
    have hn : κ*y .q*y .r ≠ 0 := mul_ne_zero
      (mul_ne_zero hκ (hq (x 1))) (hr'.trans_ne (axisSphereAngular_r_ne_zero η ρ q hρ x hx))
    apply (eq_div_iff hn).mpr
    unfold facetEquation at hF
    linear_combination hF
  funext i
  fin_cases i
  · change b 0 ^ 1 * 1 = b 0
    simp
  · rfl
  · change b 0 ^ 2 * y .p = b 0 ^ 2 * (facetSphereLatitude κ δ φ ψ U (b 1) (b 4) (b 3) (b 2)).2
    rw [hp]
  · change b 0 ^ 2 * y .z = b 0 ^ 2 * (facetSphereLatitude κ δ φ ψ U (b 1) (b 4) (b 3) (b 2)).1
    rw [hz]
  · change b 0 ^ 1 * y .r = b 0 ^ 1 * b 4
    rw [hr']

/-- On an interior latitude, the determinant of the actual smooth cube
includes the derivative of the chosen contour on the first axis. -/
theorem axisSphereRaw_det (κ δ : ℂ) (φ ψ : ℂ[X]) (hκ : κ ≠ 0) {η ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R) (q : ℝ → ℂ) (hQ : ContDiff ℝ ∞ q) (hq : ∀ t, q t ≠ 0)
    (u : ℝ → ℂ × ℂ → ℂ)
    (hC : ∀ t p, p ∈ ball 0 R ×ˢ ball 0 R →
      ContDiffAt ℝ ∞ (fun x : ℝ × (ℂ × ℂ) => u x.1 x.2) (t,p))
    (hEq : ∀ t p, p ∈ ball 0 R ×ˢ ball 0 R →
      (u t p)^2 = p.2 - φ.eval (q t) - ψ.eval p.1 - δ ∧ u t p ≠ 0)
    (x : Box) (hx : x 3 ∈ Ioo (0 : ℝ) 1) :
    let b := axisSphereAngularCoordinates η ρ q x
    let f (x : Box) := axisSphereRaw κ η ρ q u x ∘ sphereBoxNewtonCoordinate
    (Matrix.of (fun i j => fderiv ℝ f x (Pi.single j 1) i)).det =
      b 0^6 * (u (x 1) (b 4,b 2) / (κ*b 1*b 4)) *
        ((boxCircleSpeed * b 0) * deriv q (x 1) * (boxCircleSpeed * b 2) *
          (latitudeSpeed (x 3) : ℂ) * (boxCircleSpeed * b 4)) := by
  let g := axisSphereAngularCoordinates η ρ q
  let b := g x
  let P (y : Box) : ℝ × (ℂ × ℂ) := (y 1,g y 4,g y 2)
  let A (y : Box) : ℂ × ℂ × ℂ := (g y 1,g y 4,g y 2)
  let B (z : ℂ × ℂ × ℂ) := z.2.2 - φ.eval z.1 - ψ.eval z.2.1 - δ
  let a (y : Box) := u (P y).1 (P y).2
  have hG := axisSphereAngularCoordinates_contDiff η ρ q hQ
  have hP : Continuous P := (continuous_apply 1).prodMk
    (((continuous_apply 4).comp hG.continuous).prodMk ((continuous_apply 2).comp hG.continuous))
  have hA : Continuous A := ((continuous_apply 1).comp hG.continuous).prodMk
    (((continuous_apply 4).comp hG.continuous).prodMk ((continuous_apply 2).comp hG.continuous))
  have hDom (y : Box) : (P y).2 ∈ ball 0 R ×ˢ ball 0 R := by
    change (g y 4,g y 2) ∈ _
    rw [show g y 4 = (ρ : ℂ) * (sphereBoxPole (y 3) (y 4)).1 from axisSphereAngular_secondAxis η ρ q y]
    exact axisSphere_transverse_mem hρ hρR (circleMap_mem_sphere 0 hρ.le _)
      (sphereBoxPole_mem_facetSphere _ _)
  have hAnalytic : AnalyticAt ℂ B (A x) := by
    have hφ : AnalyticAt ℂ (fun z : ℂ => φ.eval z) (A x).1 :=
      (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) φ) _ (mem_univ _)
    have hψ : AnalyticAt ℂ (fun z : ℂ => ψ.eval z) (A x).2.1 :=
      (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) ψ) _ (mem_univ _)
    have hV : AnalyticAt ℂ (fun z : ℂ × ℂ × ℂ => z.2.2) (A x) :=
      analyticAt_snd.comp analyticAt_snd
    have hR : AnalyticAt ℂ (fun z : ℂ × ℂ × ℂ => z.2.1) (A x) :=
      analyticAt_fst.comp analyticAt_snd
    have hP : AnalyticAt ℂ (fun z : ℂ × ℂ × ℂ => φ.eval z.1) (A x) :=
      AnalyticAt.comp (g := fun z : ℂ => φ.eval z) (f := Prod.fst) hφ analyticAt_fst
    have hS : AnalyticAt ℂ (fun z : ℂ × ℂ × ℂ => ψ.eval z.2.1) (A x) :=
      AnalyticAt.comp (g := fun z : ℂ => ψ.eval z) (f := fun z : ℂ × ℂ × ℂ => z.2.1) hψ hR
    exact ((hV.sub hP).sub hS).sub analyticAt_const
  have hSquares (y : Box) : (a y)^2 = B (A y) ∧ a y ≠ 0 := hEq _ _ (hDom y)
  obtain ⟨U,hU,hU₀,hU₂⟩ := exists_analytic_sqrt_at_value B (A x) (a x)
    (hSquares x).2 hAnalytic (hSquares x).1
  have hLocal : a =ᶠ[𝓝 x] U ∘ A := by
    have h : ContinuousAt (fun x : ℝ × (ℂ × ℂ) => u x.1 x.2) (P x) :=
      (hC (P x).1 (P x).2 (hDom x)).continuousAt
    have ha : ContinuousAt a x := h.comp hP.continuousAt
    apply equal_near_of_squares_equal ha (hU.continuousAt.comp hA.continuousAt) hU₀.symm (hSquares x).2
    filter_upwards [hA.continuousAt hU₂] with y hy
    exact (hSquares y).1.trans hy.symm
  let h := sphereBoxLatitudeTransition κ δ φ ψ U
  let k := sphereBoxWeightedTransition
  let f (y : Box) := axisSphereRaw κ η ρ q u y ∘ sphereBoxNewtonCoordinate
  have hEvent : f =ᶠ[𝓝 x] k ∘ h ∘ g := by
    have hn : {y : Box | y 3 ∈ Ioo (0 : ℝ) 1} ∈ 𝓝 x :=
      (isOpen_Ioo.preimage (continuous_apply 3)).mem_nhds hx
    filter_upwards [hn,hLocal] with y hy hy'
    exact axisSphereRaw_eq_latitude κ δ φ ψ hκ hρ hρR q hq u (fun t p hp => (hEq t p hp).1) U y hy hy'
  have hqr : κ*b 1*b 4 ≠ 0 := mul_ne_zero (mul_ne_zero hκ (hq (x 1)))
    (axisSphereAngular_r_ne_zero η ρ q hρ x hx)
  have hg := (hG.differentiable (by simp) x).hasFDerivAt
  have hh := (sphereBoxLatitudeTransition_analyticAt κ δ φ ψ U b hqr hU).differentiableAt.hasFDerivAt
  have hk := (sphereBoxWeightedTransition_analyticAt (h b)).differentiableAt.hasFDerivAt
  have hhg := (hh.restrictScalars ℝ).comp x hg
  have hM₁ := fderiv_complexMap_realParameter_matrix hg hh
  have hM₂ := fderiv_complexMap_realParameter_matrix hhg hk
  change (Matrix.of (fun i j => fderiv ℝ f x (Pi.single j 1) i)).det = _
  rw [hEvent.fderiv_eq,hM₂,Matrix.det_mul,sphereBoxWeightedTransition_det,
    ← hhg.fderiv,hM₁,Matrix.det_mul,sphereBoxLatitudeTransition_det κ δ φ ψ U b hqr hU,
    axisSphereAngularCoordinates_det η ρ q hQ]
  rw [show h b 0 = b 0 from rfl,show U (b 1,b 4,b 2) = u (x 1) (b 4,b 2) from hU₀]
  change b 0 ^ 6 * (u (x 1) (b 4,b 2)/(κ*b 1*b 4) *
    ((boxCircleSpeed*b 0)*deriv q (x 1)*(boxCircleSpeed*b 2)*
      (latitudeSpeed (x 3) : ℂ)*(boxCircleSpeed*b 4))) = _
  rw [← mul_assoc]

#print axioms axisSphereRaw_det

end
end MumfordUpstream.CubicFacetPoleResidues
