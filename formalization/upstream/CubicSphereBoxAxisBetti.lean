import MumfordUpstream.CubicSphereBoxAxisPeriod
import MumfordUpstream.CubicSphereBoxRelativeGerm

/-! Comparison of the native cube integral with the transverse period,
and detection in the ordinary relative Betti stalk. -/

namespace MumfordUpstream.CubicFacetPoleResidues

open Complex MeasureTheory Matrix Metric Polynomial Set TopologicalSpace
open Mumford.Cubic MumfordUpstream.CubicAnalyticJets MumfordUpstream.CubicWeightedPoleChart
open MumfordUpstream.CubicCubeBettiDetection
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.DeRham.Comparison.ManifoldCubeIntegration
open scoped ContDiff Manifold

noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev Box := Fin 5 → ℝ

private theorem continuous_axisPolynomialEval (F : MvPolynomial NewtonVariable ℂ) :
    Continuous (fun x : NewtonVariable → ℂ => MvPolynomial.eval x F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using (continuous_const : Continuous (fun _ : NewtonVariable → ℂ => c))
  | add f g hf hg => simpa only [map_add, Pi.add_def] using hf.add hg
  | mul_X f i hf => simpa only [map_mul, MvPolynomial.eval_X, Pi.mul_def] using hf.mul (continuous_apply i)

theorem axisSpherePoleCoefficient_continuous
    (F N : MvPolynomial NewtonVariable ℂ) (κ : ℂ) (hκ : κ ≠ 0) {η ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R) (q : ℝ → ℂ) (hQ : ContDiff ℝ ∞ q) (hq : ∀ t, q t ≠ 0)
    (u : ℝ → ℂ × ℂ → ℂ)
    (hC : ∀ t p, p ∈ ball 0 R ×ˢ ball 0 R →
      ContDiffAt ℝ ∞ (fun x : ℝ × (ℂ × ℂ) => u x.1 x.2) (t,p))
    (hAvoid : ∀ x, MvPolynomial.eval (axisSphereRaw κ η ρ q u x) F ≠ 0) :
    Continuous (axisSpherePoleCoefficient F N κ η ρ q u) := by
  let b := axisSphereAngularCoordinates η ρ q
  let y := axisSphereRaw κ η ρ q u
  have hy : Continuous y := (axisSphereRaw_contDiff κ hκ hρ hρR q u hQ hq hC).continuous
  have hb (i : Fin 5) : Continuous (fun x : Box => b x i) :=
    (continuous_apply i).comp (axisSphereAngularCoordinates_contDiff η ρ q hQ).continuous
  let p (x : Box) : ℝ × (ℂ × ℂ) := (x 1,b x 4,b x 2)
  have hp : Continuous p := (continuous_apply 1).prodMk ((hb 4).prodMk (hb 2))
  have hU : Continuous (fun x : Box => u (p x).1 (p x).2) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hDom : (p x).2 ∈ ball 0 R ×ˢ ball 0 R := by
      change (b x 4,b x 2) ∈ _
      rw [show b x 4 = _ from axisSphereAngular_secondAxis η ρ q x]
      exact axisSphere_transverse_mem hρ hρR (circleMap_mem_sphere 0 hρ.le _)
        (sphereBoxPole_mem_facetSphere _ _)
    have h : ContinuousAt (fun z : ℝ × (ℂ × ℂ) => u z.1 z.2) (p x) :=
      (hC _ _ hDom).continuousAt
    exact h.comp hp.continuousAt
  have hLat : Continuous (fun x : Box => (latitudeSpeed (x 3) : ℂ)) :=
    Complex.continuous_ofReal.comp <|
      ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg).comp
        (continuous_apply 3)
  have hDer : Continuous (fun x : Box => deriv q (x 1)) :=
    (hQ.continuous_deriv (by simp)).comp (continuous_apply 1)
  have hN := (continuous_axisPolynomialEval N).comp hy
  have hF := (continuous_axisPolynomialEval F).comp hy
  have hRadial : Continuous (fun x : Box => b x 0^6 * MvPolynomial.eval (y x) N /
      (MvPolynomial.eval (y x) F)^2) :=
    (((hb 0).pow 6).mul hN).div (hF.pow 2) (fun x => pow_ne_zero _ (hAvoid x))
  exact (hLat.mul (hDer.mul ((((continuous_const.mul (hb 2)).mul hU).div
    (continuous_const.mul (hb 1)) (fun x => mul_ne_zero hκ (hq (x 1))))))).mul
    ((continuous_const.mul (hb 0)).mul hRadial)

private theorem axisSpherePoleCoefficient_eq_det
    (F N : MvPolynomial NewtonVariable ℂ) (κ δ : ℂ) (φ ψ : ℂ[X]) (hκ : κ ≠ 0) {η ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R) (q : ℝ → ℂ) (hQ : ContDiff ℝ ∞ q) (hq : ∀ t, q t ≠ 0)
    (u : ℝ → ℂ × ℂ → ℂ)
    (hC : ∀ t p, p ∈ ball 0 R ×ˢ ball 0 R →
      ContDiffAt ℝ ∞ (fun x : ℝ × (ℂ × ℂ) => u x.1 x.2) (t,p))
    (hEq : ∀ t p, p ∈ ball 0 R ×ˢ ball 0 R →
      (u t p)^2 = p.2 - φ.eval (q t) - ψ.eval p.1 - δ ∧ u t p ≠ 0)
    (x : Box) (hx : x 3 ∈ Ioo (0 : ℝ) 1) :
    let y := axisSphereRaw κ η ρ q u x
    let f (x : Box) := axisSphereRaw κ η ρ q u x ∘ sphereBoxNewtonCoordinate
    MvPolynomial.eval y N / (MvPolynomial.eval y F)^2 *
      (Matrix.of (fun i j => fderiv ℝ f x (Pi.single j 1) i)).det = axisSpherePoleCoefficient F N κ η ρ q u x := by
  let b := axisSphereAngularCoordinates η ρ q x
  have hq' : b 1 ≠ 0 := hq (x 1)
  have hr : b 4 ≠ 0 := by
    change (↑(ρ * Real.sin (Real.pi * x 3)) : ℂ) * sphereBoxCircle 1 (x 4) ≠ 0
    have hSin := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1)
      (by simpa only [mul_one] using mul_lt_mul_of_pos_left hx.2 Real.pi_pos)
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hρ hSin).ne')
      (by simp [sphereBoxCircle,circleMap_eq_center_iff])
  dsimp only
  rw [axisSphereRaw_det κ δ φ ψ hκ hρ hρR q hQ hq u hC hEq x hx]
  unfold axisSpherePoleCoefficient
  let y := axisSphereRaw κ η ρ q u x
  change MvPolynomial.eval y N / (MvPolynomial.eval y F)^2 *
    (b 0 ^ 6 * (u (x 1) (b 4,b 2)/(κ*b 1*b 4)) * ((boxCircleSpeed*b 0)*deriv q (x 1)*
      (boxCircleSpeed*b 2)*(latitudeSpeed (x 3) : ℂ)*(boxCircleSpeed*b 4))) =
    (latitudeSpeed (x 3) : ℂ) * (deriv q (x 1) * (boxCircleSpeed^2*b 2*u (x 1) (b 4,b 2)/(κ*b 1))) *
      ((boxCircleSpeed*b 0)*(b 0^6 * MvPolynomial.eval y N / (MvPolynomial.eval y F)^2))
  field_simp [hκ,hq',hr]
  <;> ring

/-- The integral of the actual normalized cocycle on the axis sphere
cube agrees with the scalar expression, including its cap limits. -/
theorem axisSphereCube_integral_eq_period
    (F N : MvPolynomial NewtonVariable ℂ) (ε : ℝ) (κ δ : ℂ) (φ ψ : ℂ[X]) (hκ : κ ≠ 0)
    {η ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (q : ℝ → ℂ) (hQ : ContDiff ℝ ∞ q) (hq : ∀ t, q t ≠ 0)
    (u : ℝ → ℂ × ℂ → ℂ)
    (hC : ∀ t p, p ∈ ball 0 R ×ˢ ball 0 R →
      ContDiffAt ℝ ∞ (fun x : ℝ × (ℂ × ℂ) => u x.1 x.2) (t,p))
    (hEq : ∀ t p, p ∈ ball 0 R ×ˢ ball 0 R →
      (u t p)^2 = p.2 - φ.eval (q t) - ψ.eval p.1 - δ ∧ u t p ≠ 0)
    (hSafe : ∀ x, axisSphereRaw κ η ρ q u x ∈ ball 0 ε ∧
      MvPolynomial.eval (axisSphereRaw κ η ρ q u x) F ≠ 0) :
    let σ := axisSphereCube F ε κ q u (axisSphereRaw_contDiff κ hκ hρ hρR q u hQ hq hC) hSafe
    manifoldCubeIntegration σ (sphereBoxDoublePoleSmoothCocycle F N ε).val =
      ∫ x in unitBox 5, axisSpherePoleCoefficient F N κ η ρ q u x := by
  let raw := axisSphereRaw κ η ρ q u
  let s := axisSpherePoleCoefficient F N κ η ρ q u
  let f (x : Box) := raw x ∘ sphereBoxNewtonCoordinate
  let a (x : Box) := MvPolynomial.eval (raw x) N / (MvPolynomial.eval (raw x) F)^2
  let d (x : Box) := (Matrix.of (fun i j => fderiv ℝ f x (Pi.single j 1) i)).det
  have hr := axisSphereRaw_contDiff κ hκ (η := η) hρ hρR q u hQ hq hC
  have hf : ContDiff ℝ ∞ f := contDiff_pi.mpr fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : NewtonVariable => ℂ)
      (sphereBoxNewtonCoordinate i)).contDiff.comp hr
  have ha : Continuous a := ((continuous_axisPolynomialEval N).comp hr.continuous).div
    (((continuous_axisPolynomialEval F).comp hr.continuous).pow 2) (fun x => pow_ne_zero _ (hSafe x).2)
  have hd : Continuous d := by
    apply (continuous_complexMatrixDet 5).comp
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_apply i).comp ((hf.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const))
  have hs : Continuous s := axisSpherePoleCoefficient_continuous F N κ hκ hρ hρR q hQ hq u hC
    (fun x => (hSafe x).2)
  dsimp only
  rw [axisSphereCube_integral]
  apply setIntegral_congr_fun (s := unitBox 5) measurableSet_Icc
  intro x hx
  change sphereBoxPoleFunction F N (f x) * d x = s x
  rw [show sphereBoxPoleFunction F N (f x) = a x by
    simp only [a,f,sphereBoxPoleFunction,sphereBoxCoordinateToNewton_fromNewton]]
  change a x * d x = s x
  let U (t : ℝ) := Function.update x 3 t
  have hU : Continuous U := by
    have hP : Continuous (fun t : ℝ => (x,t)) := continuous_const.prodMk continuous_id
    exact (continuous_update (3 : Fin 5)).comp hP
  let C := {t | a (U t) * d (U t) = s (U t)}
  have hClosed : IsClosed C := isClosed_eq ((ha.comp hU).mul (hd.comp hU)) (hs.comp hU)
  have hInside : Ioo (0 : ℝ) 1 ⊆ C := by
    intro t ht
    have hUt : U t 3 ∈ Ioo (0 : ℝ) 1 := by simpa only [U,Function.update_self] using ht
    exact axisSpherePoleCoefficient_eq_det F N κ δ φ ψ hκ hρ hρR q hQ hq u hC hEq (U t) hUt
  have hLat : x 3 ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨hx.1 3,hx.2 3⟩
  have he := closure_minimal hInside hClosed hLat
  change a (U (x 3))*d (U (x 3)) = s (U (x 3)) at he
  simpa only [U,Function.update_eq_self] using he

#print axioms axisSphereCube_integral_eq_period

end
end MumfordUpstream.CubicFacetPoleResidues
