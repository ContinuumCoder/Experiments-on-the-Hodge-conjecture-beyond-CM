import MumfordUpstream.CubicWeightedPoleChart
import MumfordUpstream.CubicWeightedPoleJacobian
import MumfordUpstream.CubicFacetPoleResidues
import Mathlib.Analysis.Complex.CauchyIntegral

/-! The circle in the radial coordinate integrates the actual
double-pole coefficient to the weighted initial numerator divided by the
square of the compact face equation. Higher-order terms do not enter. -/

namespace MumfordUpstream.CubicWeightedPoleChart

open Metric Polynomial Set Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open MumfordUpstream.CubicFacetPoleResidues

noncomputable section

def firstFacetCoordinates (z p q r : ℂ) : NewtonVariable → ℂ
  | .z => z
  | .p => p
  | .q => q
  | .r => r
  | .t => 1

/-- The affine chart of the first compact face is precisely the
polynomial used for the two-axis residue calculation. -/
theorem compactFirstFacet_eval (κ δ : ℂ) (f : NewtonAxis → ℂ[X])
    (hf : QuarticFaceTests δ f) (z p q r : ℂ) :
    MvPolynomial.eval (firstFacetCoordinates z p q r)
      (compactInitialFace κ δ f (fun i => (firstCompactFacetWeight i : ℝ)) 4) =
        facetEquation κ δ (f .q) (f .r) z p q r := by
  classical
  have hSum (g : NewtonAxis → MvPolynomial NewtonVariable ℂ) :
      (∑ i, g i) = g .p + g .q + g .r := by
    have h : (Finset.univ : Finset NewtonAxis) = {.p,.q,.r} := by
      ext a
      cases a <;> simp
    rw [h]
    simp [add_assoc]
  let v := firstFacetCoordinates z p q r
  have hq : MvPolynomial.eval v (axisQuartic .q (f .q)) = (f .q).eval q := by
    rw [axisQuartic_eval .q (hf.degree _).le (hf.const _) v one_ne_zero]
    simp [v, firstFacetCoordinates, NewtonAxis.coordinate]
  have hr : MvPolynomial.eval v (axisQuartic .r (f .r)) = (f .r).eval r := by
    rw [axisQuartic_eval .r (hf.degree _).le (hf.const _) v one_ne_zero]
    simp [v, firstFacetCoordinates, NewtonAxis.coordinate]
  let w (i : NewtonVariable) : ℝ := firstCompactFacetWeight i
  have hzw : 2 * w .z = 4 := by norm_num [w, firstCompactFacetWeight]
  have hcw : cubicWeight w = 4 := by norm_num [w, cubicWeight, firstCompactFacetWeight]
  have htw : 4 * w .t = 4 := by norm_num [w, firstCompactFacetWeight]
  have hwp : ¬ SelectAxis w 4 .p := by
    norm_num [w, SelectAxis, NewtonAxis.coordinate, firstCompactFacetWeight]
  have hwq : SelectAxis w 4 .q := by
    norm_num [w, SelectAxis, NewtonAxis.coordinate, firstCompactFacetWeight]
  have hwr : SelectAxis w 4 .r := by
    norm_num [w, SelectAxis, NewtonAxis.coordinate, firstCompactFacetWeight]
  change MvPolynomial.eval v (compactInitialFace κ δ f w 4) = _
  simp only [compactInitialFace, ite_eq_left hzw, ite_eq_left hcw, ite_eq_left htw,
    hSum, axisFace, ite_eq_right hwp, ite_eq_left hwq, ite_eq_left hwr, zero_add,
    map_add, hq, hr]
  simp [cubicFaceMonomial, v, firstFacetCoordinates, facetEquation]
  ring

private theorem exists_circleIntegral_weighted_doublePole (F N P Q : ℂ[X])
    (hF : F = X^4 * P) (hN : N = X * Q) (hP : P.eval 0 ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ ρ : ℝ, 0 < ρ → ρ < R →
      (∮ s in C(0, ρ), s^6 * N.eval s / (F.eval s)^2) =
        (2 * (Real.pi : ℂ) * Complex.I) * (Q.eval 0 / (P.eval 0)^2) := by
  have hOpen : IsOpen {s : ℂ | P.eval s ≠ 0} :=
    (isOpen_ne (x := (0 : ℂ))).preimage P.continuous
  obtain ⟨R,hR,hDisk⟩ := Metric.eventually_nhds_iff.mp (hOpen.mem_nhds hP)
  refine ⟨R,hR,fun ρ hρ hρR => ?_⟩
  let H (s : ℂ) := Q.eval s / (P.eval s)^2
  have hH : DifferentiableOn ℂ H (closedBall (0 : ℂ) ρ) := by
    intro s hs
    have he : P.eval s ≠ 0 := hDisk ((mem_closedBall.mp hs).trans_lt hρR)
    exact (Q.differentiable.differentiableAt.div (P.differentiable.differentiableAt.pow 2)
      (pow_ne_zero _ he)).differentiableWithinAt
  have hCircle := hH.circleIntegral_sub_inv_smul (mem_ball_self hρ : (0 : ℂ) ∈ ball 0 ρ)
  calc
    _ = ∮ s in C(0, ρ), (s - 0)⁻¹ • H s := by
      apply circleIntegral.integral_congr hρ.le
      intro s hs
      have hd := mem_sphere.mp hs
      have hs₀ : s ≠ 0 := by
        intro e
        simp only [e, dist_self] at hd
        exact hρ.ne hd
      have hPs : P.eval s ≠ 0 := hDisk (hd.trans_lt hρR)
      change s^6 * N.eval s / (F.eval s)^2 = (s - 0)⁻¹ • H s
      rw [hF,hN,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X]
      simp only [sub_zero, smul_eq_mul, H]
      field_simp
      <;> ring
    _ = _ := hCircle

/-- The radial residue in the first compact Newton chart of either
actual moving singularity. The numerator must vanish to weighted order
one, as it does for a germ vanishing at the singular point. -/
theorem movingFirstFacet_circleIntegral_doublePole
    (T : Mumford.CubicPlaneConfiguration.PlaneRows ℂ) (lam : ℂ)
    (h₀ : T.entries 0 2 ≠ 0) (h₁ : T.entries 1 2 ≠ 0)
    (hA : (coefficients T lam).a5Base ≠ 0)
    (hdet : sectionChartEvaluation T lam h₀ h₁ hA sectionFrameDeterminant ≠ 0)
    (hOpen : NewtonFaceFamily.fieldPoint (framedConfigurationPoint T lam h₀ h₁ hA hdet) ∈
      configurationNewtonFaces.principalOpen)
    (j : Fin 2) (N : MvPolynomial NewtonVariable ℂ)
    (hN : ∀ d ∈ N.support, 1 ≤ Finsupp.weight firstCompactFacetWeight d) :
    ∃ D : Fin 4 → BranchPolynomial ℂ, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
      ∀ v : NewtonVariable → ℂ,
        let H := configurationNewtonAtPoint T lam h₀ h₁ hA hdet
        let face := MvPolynomial.eval v
          (compactInitialFace (H.cubic j) (H.constant j) (H.quartic j)
            (fun i => (firstCompactFacetWeight i : ℝ)) 4)
        let numerator := MvPolynomial.eval v
          (MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 1 N)
        let sub (i : NewtonVariable) : ℂ[X] := X ^ firstCompactFacetWeight i * C (v i)
        let eqn := ((MvPolynomial.X NewtonVariable.z) ^ 2 + MvPolynomial.rename branchToNewton
          (branchCorrection D (actualFramedBranchEquation T lam h₀ h₁ hA hdet j))).eval₂ C sub
        face ≠ 0 → ∃ R : ℝ, 0 < R ∧ ∀ ρ : ℝ, 0 < ρ → ρ < R →
          (∮ s in C(0, ρ), s^6 * (N.eval₂ C sub).eval s / (eqn.eval s)^2) =
            (2 * (Real.pi : ℂ) * Complex.I) * (numerator / face^2) := by
  obtain ⟨D,hD,hD',hF⟩ := movingFirstFacet_dividedEquation T lam h₀ h₁ hA hdet hOpen j
  refine ⟨D,hD,hD',fun v => ?_⟩
  dsimp only
  intro hf
  obtain ⟨P,hP,hP'⟩ := hF v
  obtain ⟨Q,hQ,hQ'⟩ := weightedChart_divide firstCompactFacetWeight 1 v N hN
  have hP₀ : P.eval 0 ≠ 0 := hP'.trans_ne hf
  have h := exists_circleIntegral_weighted_doublePole _ _ P Q hP
    (by simpa only [pow_one] using hQ) hP₀
  rwa [hP', hQ'] at h

#print axioms movingFirstFacet_circleIntegral_doublePole
#print axioms compactFirstFacet_eval

end

end MumfordUpstream.CubicWeightedPoleChart
