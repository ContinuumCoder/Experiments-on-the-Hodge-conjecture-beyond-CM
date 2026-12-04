import MumfordUpstream.CubicMovingSphereTube
import MumfordUpstream.CubicNativeMovingGerm

/-! The radial sphere tube lies in the complement of the original
translated finite equation, via the actual frame and correction. -/

namespace MumfordUpstream.CubicAnalyticJets

open Metric MvPolynomial Set Topology
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open MumfordUpstream.CubicFacetPoleResidues MumfordUpstream.CubicWeightedPoleChart
open scoped ContDiff

noncomputable section
set_option maxHeartbeats 1000000

private def coordinatesFromNewton (x : NewtonVariable → ℂ) : Coordinates 5 :=
  Fin.snoc (x ∘ branchToNewton) (x .z)

private theorem coordinatesFromNewton_continuous : Continuous coordinatesFromNewton := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [coordinatesFromNewton, Fin.snoc_last]
    exact continuous_apply _
  · simp only [coordinatesFromNewton, Fin.snoc_castSucc, Function.comp_apply]
    exact continuous_apply _

private theorem coordinatesFromNewton_zero : coordinatesFromNewton 0 = 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [coordinatesFromNewton, Fin.snoc_last]
    rfl
  · rw [coordinatesFromNewton, Fin.snoc_castSucc]
    rfl

variable (P : PlaneRows ℂ) (lam : ℂ)
  (h₀ : P.entries 0 2 ≠ 0) (h₁ : P.entries 1 2 ≠ 0)
  (hA : (coefficients P lam).a5Base ≠ 0)
  (hdet : sectionChartEvaluation P lam h₀ h₁ hA sectionFrameDeterminant ≠ 0)

/-- From corrected weighted coordinates to the original translated
finite coordinates, applying the polynomial correction and inverse frame. -/
def movingSphereTubeChart (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ)
    (x : NewtonVariable → ℂ) : Coordinates 5 :=
  movingFrameEquiv P lam h₀ h₁ hA hdet j (correctionFive D (coordinatesFromNewton x))

theorem movingSphereTubeChart_contDiff (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ) :
    ContDiff ℝ ∞ (movingSphereTubeChart P lam h₀ h₁ hA hdet j D) := by
  have hN : ContDiff ℝ ∞ coordinatesFromNewton := by
    apply contDiff_pi.mpr
    intro i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [coordinatesFromNewton, Fin.snoc_last]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : NewtonVariable => ℂ) .z).contDiff
    · simp only [coordinatesFromNewton, Fin.snoc_castSucc, Function.comp_apply]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : NewtonVariable => ℂ)
        (branchToNewton k)).contDiff
  have hC : ContDiff ℝ ∞ (correctionFive D) :=
    contDiff_iff_contDiffAt.mpr fun x => ((analyticAt_correctionFive D x).contDiffAt).restrict_scalars ℝ
  exact (movingFrameEquiv P lam h₀ h₁ hA hdet j).toContinuousLinearMap.contDiff.restrict_scalars ℝ |>.comp
    (hC.comp hN)

theorem movingSphereTubeChart_eval (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ)
    (x : NewtonVariable → ℂ) :
    eval (movingSphereTubeChart P lam h₀ h₁ hA hdet j D x) (unframedMovingEquation P lam j) =
      eval x (X NewtonVariable.z ^ 2 + rename branchToNewton
          (branchCorrection D (actualFramedBranchEquation P lam h₀ h₁ hA hdet j))) := by
  rw [movingSphereTubeChart, unframedMovingEquation_eval_frame]
  simp only [map_add, map_pow, eval_X, eval_rename, correctionFive_last]
  have hL : correctionFive D (coordinatesFromNewton x) ∘ Fin.castSucc =
      analyticCorrection D (x ∘ branchToNewton) := by
    funext i
    rw [Function.comp_apply, correctionFive_castSucc]
    congr 1
    funext k
    change coordinatesFromNewton x k.castSucc = x (branchToNewton k)
    simp [coordinatesFromNewton]
  rw [hL, eval_branchCorrection]
  rw [coordinatesFromNewton, Fin.snoc_last]

/-- Every ball about either singular point in the original finite
coordinates contains a compact radial sphere tube in the complement.
The formula for the tube includes the actual correction and frame. -/
theorem unframedMoving_exists_sphereTube
    (hOpen : NewtonFaceFamily.fieldPoint (framedConfigurationPoint P lam h₀ h₁ hA hdet) ∈
      configurationNewtonFaces.principalOpen) (j : Fin 2) :
    let H := configurationNewtonAtPoint P lam h₀ h₁ hA hdet
    ∃ D : Fin 4 → BranchPolynomial ℂ, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
      ∃ (u : ℂ × ℂ × ℂ → ℂ) (R ρ : ℝ), 0 < ρ ∧ ρ < R ∧
        AnalyticOnNhd ℂ u (facetRootDomain R) ∧
        (∀ x ∈ facetRootDomain R,
          (u x)^2 = x.2.2 - (H.quartic j .q).eval x.1 - (H.quartic j .r).eval x.2.1 -
            H.constant j ∧ u x ≠ 0) ∧
        ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ η : ℝ, 0 < η → η < B →
          ∃ f : C((sphere (0 : ℂ) η : Set ℂ) × FacetSphereTube ρ,
              {v : Coordinates 5 // v ∈ ball 0 ε ∧
                eval v (unframedMovingEquation P lam j) ≠ 0}),
            ∀ x, (f x).val = movingSphereTubeChart P lam h₀ h₁ hA hdet j D
              (fun i => x.1.val ^ firstCompactFacetWeight i *
                facetSphereWeightedCoordinates (H.cubic j) ρ u x.2 i) := by
  obtain ⟨D,h₃,hD,u,R,ρ,hρ,hρR,hU,hEq,hLift⟩ :=
    movingFirstFacet_exists_sphereTube P lam h₀ h₁ hA hdet hOpen j
  let k := movingSphereTubeChart P lam h₀ h₁ hA hdet j D
  have hk : Continuous k :=
    (movingFrameEquiv P lam h₀ h₁ hA hdet j).continuous.comp <|
      (continuous_iff_continuousAt.mpr fun x => (analyticAt_correctionFive D x).continuousAt).comp
        coordinatesFromNewton_continuous
  have hk₀ : k 0 = 0 := by
    simp [k, movingSphereTubeChart, coordinatesFromNewton_zero, correctionFive_zero D hD]
  refine ⟨D,h₃,hD,u,R,ρ,hρ,hρR,hU,hEq,fun ε hε => ?_⟩
  have hN : k ⁻¹' ball 0 ε ∈ 𝓝 (0 : NewtonVariable → ℂ) := by
    apply ((isOpen_ball (x := (0 : Coordinates 5)) (ε := ε)).preimage hk).mem_nhds
    simpa [hk₀] using (mem_ball_self hε : (0 : Coordinates 5) ∈ ball 0 ε)
  obtain ⟨ε',hε',hSubset⟩ := Metric.mem_nhds_iff.mp hN
  obtain ⟨B,hB,hLift⟩ := hLift ε' hε'
  refine ⟨B,hB,fun η hη hηB => ?_⟩
  obtain ⟨f,hf⟩ := hLift η hη hηB
  have hz (x : (sphere (0 : ℂ) η : Set ℂ) × FacetSphereTube ρ) :
      k (f x).val ∈ ball 0 ε ∧ eval (k (f x).val) (unframedMovingEquation P lam j) ≠ 0 := by
    refine ⟨hSubset (f x).property.1,?_⟩
    change eval (movingSphereTubeChart P lam h₀ h₁ hA hdet j D (f x).val) _ ≠ 0
    rw [movingSphereTubeChart_eval]
    exact (f x).property.2
  refine ⟨⟨fun x => ⟨k (f x).val, hz x⟩,
    (hk.comp (continuous_subtype_val.comp f.continuous)).subtype_mk _⟩, fun x => ?_⟩
  change k (f x).val = _
  rw [show (f x).val = _ from funext (hf x)]

#print axioms movingSphereTubeChart_eval
#print axioms unframedMoving_exists_sphereTube

end
end MumfordUpstream.CubicAnalyticJets
