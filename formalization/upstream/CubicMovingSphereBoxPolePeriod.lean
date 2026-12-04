import MumfordUpstream.CubicSphereBoxPolePeriod
import MumfordUpstream.CubicFacetWeightOne
import Mumford.CubicComplexWitness

/-! Apply the actual smooth sphere-box period to the corrected
polynomials of the two moving cubic singularities. -/

namespace MumfordUpstream.CubicWeightedPoleChart

open Complex MeasureTheory Metric Polynomial Set
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open MumfordUpstream.CubicAnalyticJets MumfordUpstream.CubicFacetPoleResidues

noncomputable section
set_option maxHeartbeats 2200000

/-- For the actual corrected finite polynomials at either singular
section, the five-box residue reads the `t)-linear coefficient of
every double-pole numerator vanishing at the origin. -/
theorem movingFirstFacet_sphereBoxDoublePole_period
    (T : PlaneRows ℂ) (lam : ℂ)
    (h₀ : T.entries 0 2 ≠ 0) (h₁ : T.entries 1 2 ≠ 0)
    (hA : (coefficients T lam).a5Base ≠ 0)
    (hdet : sectionChartEvaluation T lam h₀ h₁ hA sectionFrameDeterminant ≠ 0)
    (hOpen : NewtonFaceFamily.fieldPoint (framedConfigurationPoint T lam h₀ h₁ hA hdet) ∈
      configurationNewtonFaces.principalOpen) (j : Fin 2) :
    let H := configurationNewtonAtPoint T lam h₀ h₁ hA hdet
    ∃ D : Fin 4 → BranchPolynomial ℂ, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
      ∃ (u : ℂ × ℂ × ℂ → ℂ) (R ρ : ℝ) (hρ : 0 < ρ), ρ < R ∧ u (0,0,0) ≠ 0 ∧
        AnalyticOnNhd ℂ u (facetRootDomain R) ∧
        (∀ x ∈ facetRootDomain R, (u x)^2 = x.2.2 - (H.quartic j .q).eval x.1 -
          (H.quartic j .r).eval x.2.1 - H.constant j) ∧
        ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ (η : ℝ) (hη : 0 < η), η < B →
          let F := MvPolynomial.X NewtonVariable.z ^ 2 + MvPolynomial.rename branchToNewton
            (branchCorrection D (actualFramedBranchEquation T lam h₀ h₁ hA hdet j))
          (∀ x, sphereBoxRadialRaw (H.cubic j) hη hρ u x ∈ ball 0 ε ∧
            MvPolynomial.eval (sphereBoxRadialRaw (H.cubic j) hη hρ u x) F ≠ 0) ∧
          ∀ N : MvPolynomial NewtonVariable ℂ, N.coeff 0 = 0 →
            (∫ x in unitBox 5, sphereBoxDoublePoleCoefficient F N (H.cubic j) hη hρ u x) =
              -2 * boxCircleSpeed^4 * (N.coeff (Finsupp.single .t 1) / (H.cubic j * (2 * u (0,0,0)))) := by
  let H := configurationNewtonAtPoint T lam h₀ h₁ hA hdet
  have hc : H.certificate ≠ 0 :=
    (configurationNewtonFaces.fieldPoint_mem_principalOpen _).mp hOpen
  obtain ⟨hκ,hTests⟩ := H.quarticFaceTests_of_certificate_ne_zero hc j
  have hq : (H.quartic j .q).eval 0 = 0 :=
    (Polynomial.coeff_zero_eq_eval_zero _).symm.trans (hTests.const _)
  have hr : (H.quartic j .r).eval 0 = 0 :=
    (Polynomial.coeff_zero_eq_eval_zero _).symm.trans (hTests.const _)
  obtain ⟨u,R,hR,hU,hEq⟩ := exists_facetAnalyticRoot (H.constant j)
    (H.quartic j .q) (H.quartic j .r) hTests.delta_ne_zero hq hr
  let ρ := R/2
  have hρ : 0 < ρ := half_pos hR
  have hρR : ρ < R := half_lt_self hR
  have hU₀ : u (0,0,0) ≠ 0 :=
    (hEq _ ⟨mem_ball_self hR,mem_ball_self hR,mem_ball_self hR⟩).2
  let g := facetSphereWeightedCoordinates (H.cubic j) ρ u
  have hg : Continuous g :=
    continuous_firstFacetFamily _ (facetSphereTubeCoordinates_continuous _ hκ hρ hρR u hU.continuousOn)
  let A := range g
  have hA' : IsCompact A := isCompact_range hg
  obtain ⟨D,G,hD₀,hD,hG,hForm⟩ := actualFramedEquation_normalForm_on_open T lam h₀ h₁ hA hdet hOpen j
  let Q := normalizedLocalPolynomial (H.cubic j) (H.constant j) (H.quartic j) + G
  obtain ⟨hMin,hInitial⟩ :=
    firstFacet_minAndInitial (H.cubic j) (H.constant j) (H.quartic j) G hG
  have hFaceE (x : FacetSphereTube ρ) :
      MvPolynomial.eval (g x) (MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 4 Q) =
        x.2.1.val := by
    rw [hInitial]
    exact (compactFirstFacet_eval _ _ _ hTests _ _ _ _).trans
      (facetSphereTubeCoordinates_equation _ _ _ _ hκ hρ hρR u (fun p hp => (hEq p hp).1) x)
  have hCircle (x : sphere (0 : ℂ) ρ) : x.val ≠ 0 := by
    have h := mem_sphere_zero_iff_norm.mp x.property
    intro hz
    rw [hz,norm_zero] at h
    exact (ne_of_gt hρ) h.symm
  have hFace : ∀ v ∈ A,
      MvPolynomial.eval v (MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 4 Q) ≠ 0 := by
    rintro v ⟨x,rfl⟩
    exact (hFaceE x).trans_ne (hCircle x.2.1)
  obtain ⟨b,hb,hPuncture⟩ := exists_uniform_punctured_weightedChart
    firstCompactFacetWeight 4 Q hMin A hA' hFace
  refine ⟨D,hD₀,hD,u,R,ρ,hρ,hρR,hU₀,hU,fun x hx => (hEq x hx).1,fun ε hε => ?_⟩
  have hw (i : NewtonVariable) : firstCompactFacetWeight i ≠ 0 := by cases i <;> decide
  obtain ⟨c,hc,hBall⟩ := exists_uniform_weightedRadial_mem_nhds firstCompactFacetWeight hw A hA'
    (ball 0 ε) isOpen_ball (mem_ball_self hε)
  refine ⟨min b c, lt_min hb hc, fun η hη hηB => ?_⟩
  dsimp only
  rw [hForm]
  have hDisk (x : FacetSphereTube ρ) (s : ℂ) (hs : s ∈ closedBall 0 η) (hs₀ : s ≠ 0) :
      MvPolynomial.eval (fun i => s^firstCompactFacetWeight i*g x i) Q ≠ 0 :=
    hPuncture _ (mem_range_self x) s hs₀
      ((mem_closedBall_zero_iff.mp hs).trans_lt (hηB.trans_le (min_le_left _ _)))
  refine ⟨fun x => ?_, fun N hN => ?_⟩
  · let p := sphereBoxParameters hη hρ x
    have hs := mem_sphere_zero_iff_norm.mp p.1.property
    have hs₀ : p.1.val ≠ 0 := by
      intro h
      rw [h,norm_zero] at hs
      exact (ne_of_gt hη) hs.symm
    exact ⟨hBall _ (mem_range_self p.2) _ (hs.trans_lt (hηB.trans_le (min_le_right _ _))),
      hDisk p.2 p.1.val (sphere_subset_closedBall p.1.property) hs₀⟩
  · rw [sphereBoxDoublePole_period Q N (H.cubic j) (H.constant j) (H.quartic j .q) (H.quartic j .r)
      hκ hη hρ hρR u hU hEq hMin (firstFacet_support_minOne_of_const_eq_zero N hN)
      _ _ _ (firstFacet_weightOne_component N) hFaceE hDisk]
    ring

#print axioms movingFirstFacet_sphereBoxDoublePole_period

end
end MumfordUpstream.CubicWeightedPoleChart
