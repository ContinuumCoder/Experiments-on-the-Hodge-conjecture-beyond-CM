import MumfordUpstream.CubicSphereBoxAxisBetti
import MumfordUpstream.CubicWitnessAxisChart

/-! The first-axis period detects a nonzero weight-one axis jet in the
ordinary relative Betti stalk of each original corrected singularity. -/

namespace MumfordUpstream.CubicAnalyticJets

open Complex Metric Polynomial Set Topology
open Mumford.Cubic Mumford.CubicPlaneConfiguration MumfordUpstream.CubicWeightedPoleChart
open MumfordUpstream.CubicFacetPoleResidues MumfordUpstream.CubicCubeBettiDetection
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.DeRham.Comparison.ManifoldCubeIntegration
open scoped ContDiff Manifold

noncomputable section
set_option maxHeartbeats 4400000
attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private theorem witnessAxis_q_exists_smooth_root (j : Fin 2) :
    let H := checkedFaceCoefficients ℂ
    ∃ (q z : ℝ → ℂ) (R : ℝ), 0 < R ∧ ContDiff ℝ ∞ q ∧ Function.Periodic q 1 ∧
      Function.Periodic z 1 ∧ (∀ t, q t ≠ 0 ∧ z t ≠ 0) ∧
      (∀ t, (z t)^2 + (H.quartic j .q).eval (q t) + H.constant j = 0) ∧
      let u := axisTransverseRoot z (H.quartic j .r)
      (∀ t p, p ∈ ball 0 R ×ˢ ball 0 R →
        ContDiffAt ℝ ∞ (fun x : ℝ × (ℂ × ℂ) => u x.1 x.2) (t,p)) ∧
      (∀ t, u t (0,0) = z t ∧ AnalyticOnNhd ℂ (u t) (ball 0 R ×ˢ ball 0 R) ∧
        ∀ p ∈ ball 0 R ×ˢ ball 0 R, (u t p)^2 = (z t)^2 + p.2 - (H.quartic j .r).eval p.1 ∧ u t p ≠ 0) ∧
      (∫ t in (0 : ℝ)..1, deriv q t / z t) ≠ 0 := by
  let H := checkedFaceCoefficients ℂ
  obtain ⟨q,z,hQp,hZp,hQ,hZ,hE,hPeriod⟩ := witnessAxis_exists_smooth_closed_period j .q
  have hψ : (H.quartic j .r).eval 0 = 0 :=
    (Polynomial.coeff_zero_eq_eval_zero _).symm.trans (H.constant_zero j .r)
  obtain ⟨R,hR,hC,hU⟩ := exists_axisTransverseRoot_smooth z (H.quartic j .r) hψ hZ hZp
    (fun t => (hE t).2.2)
  exact ⟨q,z,R,hR,hQ,hQp,hZp,fun t => (hE t).2,fun t => (hE t).1,hC,hU,hPeriod⟩

/-- In either corrected local witness equation with the prescribed
normal form, the ordinary relative germ detects a nonzero first-axis
jet once the radial coefficient has vanished. -/
theorem checkedFace_qJet_betti_ne_zero (j : Fin 2) (F N : MvPolynomial NewtonVariable ℂ)
    (hF : ∀ d ∈ F.support, 4 ≤ Finsupp.weight firstCompactFacetWeight d)
    (hInitial : let H := checkedFaceCoefficients ℂ
      MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 4 F =
        compactInitialFace (H.cubic j) (H.constant j) (H.quartic j)
          (fun i => (firstCompactFacetWeight i : ℝ)) 4)
    (hN : N.coeff 0 = 0) (hNt : N.coeff (Finsupp.single .t 1) = 0)
    (hNq : N.coeff (Finsupp.single .q 1) ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    sphereBoxDoublePoleBettiClass F N ε ≠ 0 := by
  let H := checkedFaceCoefficients ℂ
  let κ := H.cubic j
  let δ := H.constant j
  let φ := H.quartic j .q
  let ψ := H.quartic j .r
  have hc : H.certificate ≠ 0 := checkedFaceCoefficients_certificate_ne_zero ℂ
  obtain ⟨hκ,hTests⟩ := H.quarticFaceTests_of_certificate_ne_zero hc j
  obtain ⟨q,z,R,hR,hQ,hQp,hZp,hNZ,hZEq,hC,hU,hNonzero⟩ := witnessAxis_q_exists_smooth_root j
  let u := axisTransverseRoot z ψ
  let ρ := R/2
  have hρ : 0 < ρ := half_pos hR
  have hρR : ρ < R := half_lt_self hR
  have hUp : Function.Periodic u 1 := axisTransverseRoot_periodic z ψ hZp
  have hq (t : ℝ) : q t ≠ 0 := (hNZ t).1
  have hz (t : ℝ) : z t ≠ 0 := (hNZ t).2
  have hEq (t : ℝ) (p : ℂ × ℂ) (hp : p ∈ ball 0 R ×ˢ ball 0 R) :
      (u t p)^2 = p.2 - φ.eval (q t) - ψ.eval p.1 - δ ∧ u t p ≠ 0 := by
    have he := (hU t).2.2 p hp
    refine ⟨?_,he.2⟩
    rw [he.1]
    linear_combination hZEq t
  obtain ⟨η,hη,hDisk⟩ := axisSphere_exists_radial_safe κ δ (H.quartic j) hTests hκ hρ hρR
    q hQ hQp hq u hUp hC (fun t p hp => (hEq t p hp).1) F hF hInitial ε hε
  have hSafe (x : Fin 5 → ℝ) : axisSphereRaw κ η ρ q u x ∈ ball 0 ε ∧
      MvPolynomial.eval (axisSphereRaw κ η ρ q u x) F ≠ 0 := by
    have hV : sphereBoxCircle ρ (x 2) ∈ sphere (0 : ℂ) ρ := circleMap_mem_sphere 0 hρ.le _
    have hs : sphereBoxCircle η (x 0) ∈ sphere (0 : ℂ) η := circleMap_mem_sphere 0 hη.le _
    have hs₀ : sphereBoxCircle η (x 0) ≠ 0 := by
      simp [sphereBoxCircle,circleMap_eq_center_iff,hη.ne']
    exact hDisk (x 1) _ hV _ (sphereBoxPole_mem_facetSphere _ _) _ (sphere_subset_closedBall hs) hs₀
  let a := N.coeff (Finsupp.single .q 1)
  let b := N.coeff (Finsupp.single .r 1)
  have hFaceN : MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 1 N =
        MvPolynomial.C a * MvPolynomial.X .q + MvPolynomial.C b * MvPolynomial.X .r := by
    simpa [a,b,hNt] using firstFacet_weightOne_component N
  have hCoeff := axisSpherePole_iteratedPeriod F N κ a b hκ hη hρ hρR q z hq hz u ψ
    (fun t => (hU t).2.1) (fun t => (hU t).1) (fun t p hp => ((hU t).2.2 p hp).1)
    hF (firstFacet_support_minOne_of_const_eq_zero N hN) hFaceN
    (fun t v hv w hw => axisSpherePoint_initial κ δ (H.quartic j) hTests hκ hρ hρR
      q hq u (fun t p hp => (hEq t p hp).1) t v hv w hw F hInitial)
    (fun t v hv w hw s hs hs₀ => (hDisk t v hv w hw s hs hs₀).2)
  have hsmooth := axisSphereRaw_contDiff κ hκ (η := η) hρ hρR q u hQ hq hC
  let σ := axisSphereCube F ε κ q u hsmooth hSafe
  have hQ₁ : q 1 = q 0 := by simpa only [zero_add] using hQp 0
  have hU₁ : u 1 = u 0 := by simpa only [zero_add] using hUp 0
  have hFaces := axisSphereCube_faces F ε κ q u hQ₁ hU₁ hsmooth hSafe
  have hI := axisSphereCube_integral_eq_period F N ε κ δ φ ψ hκ hρ hρR q hQ hq u hC hEq hSafe
  have hCont := axisSpherePoleCoefficient_continuous F N κ hκ hρ hρR q hQ hq u hC (fun x => (hSafe x).2)
  dsimp only at hI
  rw [unitBoxIntegral_nestedSphereRadial _ hCont,hCoeff] at hI
  have hSpeed : boxCircleSpeed ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  apply cubeIntegration_singularClass_ne_zero (n := 4) σ hFaces
  exact hI.trans_ne (mul_ne_zero hSpeed (mul_ne_zero (by norm_num) (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ hSpeed) (div_ne_zero hNq (mul_ne_zero hκ two_ne_zero))) hNonzero)))

/-- At both actual singular points of the ordered witness, a nonzero
first-axis derivative of a normalized pole with zero radial derivative
 gives a nonzero ordinary relative Betti germ. -/
theorem witness_doublePole_qJet_germ_ne_zero (j : Fin 2) :
    ∃ (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0)
      (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
      (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
      (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0),
      ∃ D : Fin 4 → BranchPolynomial ℂ, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
        let F := MvPolynomial.X NewtonVariable.z ^ 2 + MvPolynomial.rename branchToNewton
          (branchCorrection D (actualFramedBranchEquation (witnessRows ℂ) 8 h₀ h₁ hA hdet j))
        ∀ (r : ℝ) (hr : 0 < r) (N : MvPolynomial NewtonVariable ℂ),
          N.coeff 0 = 0 → N.coeff (Finsupp.single .t 1) = 0 → N.coeff (Finsupp.single .q 1) ≠ 0 →
            sphereBoxDoublePoleRelativeGerm F N r hr ≠ 0 := by
  obtain ⟨h₀,h₁,hA,hdet,hOpen⟩ := witness_complex_mem_configurationNewtonOpen
  obtain ⟨D,G,hD₀,hD,hG,hForm⟩ := actualFramedEquation_normalForm_on_open
    (witnessRows ℂ) 8 h₀ h₁ hA hdet hOpen j
  rw [witness_complex_checkedFace_eq h₀ h₁ hA hdet] at hForm
  let H := checkedFaceCoefficients ℂ
  let F := normalizedLocalPolynomial (H.cubic j) (H.constant j) (H.quartic j) + G
  obtain ⟨hMin,hInitial⟩ := firstFacet_minAndInitial (H.cubic j) (H.constant j) (H.quartic j) G hG
  refine ⟨h₀,h₁,hA,hdet,D,hD₀,hD,?_⟩
  dsimp only
  rw [hForm]
  intro r hr N hN hNt hNq
  exact sphereBoxDoublePoleRelativeGerm_ne_zero F N hr (fun s hs _ =>
    sphereBoxDoublePoleRelativeBettiClass_ne_zero F N s hs
      (checkedFace_qJet_betti_ne_zero j F N hMin hInitial hN hNt hNq s hs))

#print axioms checkedFace_qJet_betti_ne_zero
#print axioms witness_doublePole_qJet_germ_ne_zero

end
end MumfordUpstream.CubicAnalyticJets
