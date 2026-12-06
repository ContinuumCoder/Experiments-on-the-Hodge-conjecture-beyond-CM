import MumfordUpstream.CubicMovingCorrectedRelativeBetti
import MumfordUpstream.CubicWitnessAllAxisStalks

/-! A vanishing ordinary local relative class forces the branch jet of
the actual moving numerator to vanish, by testing it in the corrected
polynomial coordinates. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory HomologicalComplex Metric MvPolynomial Set TopologicalSpace
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAnalyticJets MumfordUpstream.ProjectiveHypersurfaceFilteredPoles
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open scoped Topology ContDiff

noncomputable section

set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev T (q : CubicPlaneParameter) := divisorChartComplement (movingCubicDivisorAtlas q) finiteEChart

private theorem exists_radius_movingCorrectedChart_maps
    (q : CubicPlaneParameter)
    (h₀ : q.rows.entries 0 2 ≠ 0) (h₁ : q.rows.entries 1 2 ≠ 0) (hA : (coefficients q.rows q.2).a5Base ≠ 0)
    (hdet : sectionChartEvaluation q.rows q.2 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
    (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ) (hD : ∀ i, (D i).IsHomogeneous 2)
    (V : Opens AmbientModel) (hV : witnessAffineToAmbientModel (actualFramedCenter q.rows q.2 j) ∈ V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : AmbientModel, sphereBoxCoordinateToNewton x ∈ ball 0 ε →
      movingCorrectedChart q.rows q.2 h₀ h₁ hA hdet j D x ∈ V := by
  let f := movingCorrectedChart q.rows q.2 h₀ h₁ hA hdet j D
  have hU : f ⁻¹' (V : Set AmbientModel) ∈ 𝓝 (0 : AmbientModel) := by
    apply (V.isOpen.preimage (movingCorrectedChart_contDiff q.rows q.2 h₀ h₁ hA hdet j D).continuous).mem_nhds
    change movingCorrectedChart q.rows q.2 h₀ h₁ hA hdet j D 0 ∈ V
    rwa [movingCorrectedChart_zero _ _ _ _ _ _ _ _ hD]
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨ε,hε,fun x hx => hsub ?_⟩
  rw [mem_ball_zero_iff,pi_norm_lt_iff hε] at hx ⊢
  intro i
  fin_cases i
  · exact hx .t
  · exact hx .q
  · exact hx .p
  · exact hx .z
  · exact hx .r

/-- At each marked point of the Newton open, the zero local relative
class forces a constrained double pole to have zero branch jet. -/
theorem movingPole_analyticPointIdeal_of_local_relative_zero
    (q : CubicPlaneParameter)
    (h₀ : q.rows.entries 0 2 ≠ 0) (h₁ : q.rows.entries 1 2 ≠ 0) (hA : (coefficients q.rows q.2).a5Base ≠ 0)
    (hdet : sectionChartEvaluation q.rows q.2 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
    (hOpen : NewtonFaceFamily.fieldPoint (framedConfigurationPoint q.rows q.2 h₀ h₁ hA hdet) ∈
      configurationNewtonFaces.principalOpen)
    (j : Fin 2) (V : Opens AmbientModel) (hV : witnessAffineToAmbientModel (actualFramedCenter q.rows q.2 j) ∈ V)
    (form : Holomorphic.DeRhamComplex.forms AmbientModel (↥(V ⊓ T q)) 5)
    (N : MvPolynomial (Fin 5) ℂ) (hN₀ : eval (0 : Coordinates 5) N = 0)
    (hN : ∀ (x : ↥(V ⊓ T q)) (v : Fin 5 → AmbientModel),
      (holomorphicChartCoefficients _ 5 form).val x v =
        (eval ((witnessAffineToAmbientModel.symm x.val) - actualFramedCenter q.rows q.2 j) N /
          (cubicAnalyticEquation (coefficients q.rows q.2) finiteEChart x.val)^2) * (normalizedPatchFrame 0).det v)
    (hZero : movingChartHolomorphicTopClass q V form = 0) :
    polynomialGerm 5 N ∈ analyticPointIdeal := by
  obtain ⟨D,-,hD,hDetected⟩ := moving_doublePole_branchJet_germ_ne_zero_on_Newton_open q.rows q.2 h₀ h₁ hA hdet hOpen j
  obtain ⟨ε,hε,hMaps⟩ := exists_radius_movingCorrectedChart_maps q h₀ h₁ hA hdet j D hD V hV
  let M := movingCorrectedPoleNumerator q h₀ h₁ hA hdet j D N
  let F := movingCorrectedEquation q h₀ h₁ hA hdet j D
  have hBetti : sphereBoxDoublePoleRelativeBettiClass F M ε = 0 := by
    rw [← movingCorrectedPole_relativePullback q h₀ h₁ hA hdet j D ε V hMaps form N hN,hZero,map_zero]
  by_contra hJet
  obtain ⟨hM₀,hM⟩ := correctedFinitePoleNumerator_branchJet q.rows q.2 h₀ h₁ hA hdet j D hD N hN₀ hJet
  have hc := witnessCorrectedVolumeFactor_ne_zero
  have hM₀' : M.coeff 0 = 0 := by
    change (C witnessCorrectedVolumeFactor * correctedFinitePoleNumerator q.rows q.2 h₀ h₁ hA hdet j D N).coeff 0 = 0
    rw [coeff_C_mul,hM₀,mul_zero]
  have hM' : M.coeff (Finsupp.single .t 1) ≠ 0 ∨ ∃ a : NewtonAxis, M.coeff (Finsupp.single a.coordinate 1) ≠ 0 := by
    rcases hM with h|⟨a,h⟩
    · exact Or.inl (by simpa [M,movingCorrectedPoleNumerator,coeff_C_mul] using mul_ne_zero hc h)
    · exact Or.inr ⟨a,by simpa [M,movingCorrectedPoleNumerator,coeff_C_mul] using mul_ne_zero hc h⟩
  apply hDetected ε hε M hM₀' hM'
  change sphereBoxDoublePoleRelativeGerm F M ε hε = 0
  rw [sphereBoxDoublePoleRelativeGerm,hBetti,map_zero]

#print axioms movingPole_analyticPointIdeal_of_local_relative_zero

end
end MumfordUpstream.CubicAmbientTopology
