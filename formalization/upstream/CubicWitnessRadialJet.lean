import MumfordUpstream.CubicSphereBoxHolomorphicDetection

/-! Radial jet detection for a specified normalized equation, so the
radial and axis tests can be used in the same corrected coordinates. -/

namespace MumfordUpstream.CubicAnalyticJets

open Complex Metric Polynomial Set
open Mumford.Cubic MumfordUpstream.CubicFacetPoleResidues MumfordUpstream.CubicWeightedPoleChart
open MumfordUpstream.CubicCubeBettiDetection
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.DeRham.Comparison.ManifoldCubeIntegration
open scoped ContDiff Manifold

noncomputable section
set_option maxHeartbeats 3200000
attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

/-- For every certified compact Newton face, the ordinary Betti class
detects the radial coefficient of the numerator. -/
theorem normalized_radialJet_betti_ne_zero (κ δ : ℂ) (f : NewtonAxis → ℂ[X])
    (hκ : κ ≠ 0) (hTests : QuarticFaceTests δ f)
    (G N : MvPolynomial NewtonVariable ℂ) (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i)
    (hN : N.coeff 0 = 0) (hNt : N.coeff (Finsupp.single .t 1) ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    let F := normalizedLocalPolynomial κ δ f + G
    sphereBoxDoublePoleBettiClass F N ε ≠ 0 := by
  let φ := f .q
  let ψ := f .r
  let F := normalizedLocalPolynomial κ δ f + G
  have hφ : φ.eval 0 = 0 := (Polynomial.coeff_zero_eq_eval_zero _).symm.trans (hTests.const .q)
  have hψ : ψ.eval 0 = 0 := (Polynomial.coeff_zero_eq_eval_zero _).symm.trans (hTests.const .r)
  obtain ⟨u,R,hR,hu,hRoot⟩ := exists_facetAnalyticRoot δ φ ψ hTests.delta_ne_zero hφ hψ
  let ρ := R/2
  have hρ : 0 < ρ := half_pos hR
  have hρR : ρ < R := half_lt_self hR
  let g := facetSphereWeightedCoordinates κ ρ u
  have hg : Continuous g := continuous_firstFacetFamily _
    (facetSphereTubeCoordinates_continuous _ hκ hρ hρR u hu.continuousOn)
  let A := range g
  have hA : IsCompact A := isCompact_range hg
  obtain ⟨hMin,hInitial⟩ := firstFacet_minAndInitial κ δ f G hG
  have hFaceE (x : FacetSphereTube ρ) : MvPolynomial.eval (g x)
      (MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 4 F) = x.2.1.val := by
    rw [hInitial]
    exact (compactFirstFacet_eval κ δ f hTests _ _ _ _).trans
      (facetSphereTubeCoordinates_equation κ δ φ ψ hκ hρ hρR u (fun p hp => (hRoot p hp).1) x)
  have hcirc (v : sphere (0 : ℂ) ρ) : v.val ≠ 0 := by
    have hv := mem_sphere_zero_iff_norm.mp v.property
    intro h
    rw [h,norm_zero] at hv
    exact hρ.ne' hv.symm
  have hFace : ∀ x ∈ A, MvPolynomial.eval x
      (MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 4 F) ≠ 0 := by
    rintro x ⟨y,rfl⟩
    exact (hFaceE y).trans_ne (hcirc y.2.1)
  obtain ⟨d,hd,hPuncture⟩ := exists_uniform_punctured_weightedChart firstCompactFacetWeight 4 F hMin A hA hFace
  have hw (i : NewtonVariable) : firstCompactFacetWeight i ≠ 0 := by cases i <;> decide
  obtain ⟨c,hc,hBall⟩ := exists_uniform_weightedRadial_mem_nhds firstCompactFacetWeight hw A hA
    (ball 0 ε) isOpen_ball (mem_ball_self hε)
  let η := min d c / 2
  have hη : 0 < η := half_pos (lt_min hd hc)
  have hηmin : η < min d c := half_lt_self (lt_min hd hc)
  have hD (x : FacetSphereTube ρ) (v : ℂ) (hv : v ∈ closedBall 0 η) (hv₀ : v ≠ 0) :
      MvPolynomial.eval (fun i => v ^ firstCompactFacetWeight i * g x i) F ≠ 0 :=
    hPuncture _ (mem_range_self x) v hv₀
      ((mem_closedBall_zero_iff.mp hv).trans_lt (hηmin.trans_le (min_le_left _ _)))
  have hSafe (x : Fin 5 → ℝ) : sphereBoxRadialRaw κ hη hρ u x ∈ ball 0 ε ∧
      MvPolynomial.eval (sphereBoxRadialRaw κ hη hρ u x) F ≠ 0 := by
    let p := sphereBoxParameters hη hρ x
    have hs := mem_sphere_zero_iff_norm.mp p.1.property
    have hs₀ : p.1.val ≠ 0 := by
      intro h
      rw [h,norm_zero] at hs
      exact hη.ne' hs.symm
    exact ⟨hBall _ (mem_range_self p.2) _ (hs.trans_lt (hηmin.trans_le (min_le_right _ _))),
      hD p.2 p.1.val (sphere_subset_closedBall p.1.property) hs₀⟩
  let σ := sphereBoxCorrectedCube F ε κ hκ hη hρ hρR u hu hSafe
  have hFaces := sphereBoxCorrectedCube_faces F ε κ hκ hη hρ hρR u hu hSafe
  have hI := sphereBoxCorrectedCube_integral F N ε κ δ φ ψ hκ hη hρ hρR u hu
    (fun p hp => (hRoot p hp).1) hSafe
  have hPeriod := sphereBoxDoublePole_period F N κ δ φ ψ hκ hη hρ hρR u hu hRoot hMin
    (firstFacet_support_minOne_of_const_eq_zero N hN) _ _ _ (firstFacet_weightOne_component N) hFaceE hD
  have hSpeed : boxCircleSpeed ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  have hU₀ : u (0,0,0) ≠ 0 := (hRoot _ ⟨mem_ball_self hR,mem_ball_self hR,mem_ball_self hR⟩).2
  exact cubeIntegration_singularClass_ne_zero (n := 4) σ hFaces _
    (hI.trans_ne (hPeriod.trans_ne (mul_ne_zero hSpeed (mul_ne_zero (by norm_num)
      (mul_ne_zero (pow_ne_zero _ hSpeed) (div_ne_zero hNt (mul_ne_zero hκ (mul_ne_zero two_ne_zero hU₀))))))))

theorem normalizedWitness_radialJet_betti_ne_zero (j : Fin 2)
    (G N : MvPolynomial NewtonVariable ℂ) (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i)
    (hN : N.coeff 0 = 0) (hNt : N.coeff (Finsupp.single .t 1) ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    let H := checkedFaceCoefficients ℂ
    let F := normalizedLocalPolynomial (H.cubic j) (H.constant j) (H.quartic j) + G
    sphereBoxDoublePoleBettiClass F N ε ≠ 0 := by
  let H := checkedFaceCoefficients ℂ
  obtain ⟨hκ,hTests⟩ := H.quarticFaceTests_of_certificate_ne_zero (checkedFaceCoefficients_certificate_ne_zero ℂ) j
  exact normalized_radialJet_betti_ne_zero (H.cubic j) (H.constant j) (H.quartic j) hκ hTests G N hG hN hNt ε hε

#print axioms normalized_radialJet_betti_ne_zero
#print axioms normalizedWitness_radialJet_betti_ne_zero

end
end MumfordUpstream.CubicAnalyticJets
