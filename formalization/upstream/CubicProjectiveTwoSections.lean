import MumfordUpstream.CubicProjectiveNearSections

/-! Compactness and uniform local isolation give exclusion of extra
projective Jacobian points near the witness. -/

namespace MumfordUpstream.CubicAmbientTopology

open Filter Topology Set MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAnalyticJets MumfordUpstream.CubicAlgebraicAnalyticEquations
open MumfordUpstream.CubicProjectiveTopology

noncomputable section

private def finiteAffineChart (x : Coordinates 5) : CompactAmbient :=
  ambientChartParametrization finiteEChart (witnessAffineToAmbientModel x)

private theorem isOpenMap_finiteAffineChart : IsOpenMap finiteAffineChart :=
  (ambientChartParametrization_isOpenEmbedding finiteEChart).isOpenMap.comp
    witnessAffineToAmbientModel.toHomeomorph.isOpenMap

def witnessSectionCoordinates (j : Fin 2) : Coordinates 5 :=
  if j = 0 then witnessPoint0Coordinates else witnessPoint1Coordinates

private theorem witnessPoints_subset_coordinate_sections :
    witnessInclusion '' compactWitnessPoints ⊆ Set.range (finiteAffineChart ∘ witnessSectionCoordinates) := by
  rintro _ ⟨p, hp, rfl⟩
  have h := (show p = compactWitnessPoint0 ∨ p = compactWitnessPoint1 by
    simpa only [compactWitnessPoints, mem_insert_iff, mem_singleton_iff] using hp)
  rcases h with rfl | rfl
  · exact ⟨0, witnessAffine_chart_matches_embedding witnessAffinePoint0⟩
  · exact ⟨1, witnessAffine_chart_matches_embedding witnessAffinePoint1⟩

/-- The global family has no additional projective Jacobian points once
each of the two moving affine gradients is uniformly isolated. -/
theorem eventually_cubicJacobian_subset_movingSections
    {T : Type*} {l : Filter T} (P : T → PlaneRows ℂ) (lambdaValue : T → ℂ)
    (hCoeff : Tendsto (fun t => cubicCoefficientCoordinates (coefficients (P t) (lambdaValue t))) l
      (𝓝 (cubicCoefficientCoordinates witnessCoefficients)))
    (hCenters : ∀ j, Tendsto (fun t => actualFramedCenter (P t) (lambdaValue t) j) l
      (𝓝 (witnessSectionCoordinates j)))
    (hLocal : ∀ j, ∃ r : ℝ, 0 < r ∧ ∀ᶠ t in l, ∀ x : Coordinates 5,
      ‖x‖ < r → (∀ i, eval x (pderiv i (unframedMovingEquation (P t) (lambdaValue t) j)) = 0) → x = 0) :
    ∀ᶠ t in l, cubicProjectiveJacobianLocus (coefficients (P t) (lambdaValue t)) ⊆
      Set.range (movingSectionAmbientPoint (P t) (lambdaValue t)) := by
  choose r hr hSmall using hLocal
  let U := ⋃ j, finiteAffineChart '' Metric.ball (witnessSectionCoordinates j) (r j / 2)
  have hU : IsOpen U := isOpen_iUnion fun _ => isOpenMap_finiteAffineChart _ Metric.isOpen_ball
  have hw : witnessInclusion '' compactWitnessPoints ⊆ U := by
    intro z hz
    obtain ⟨j,rfl⟩ := witnessPoints_subset_coordinate_sections hz
    exact mem_iUnion.mpr ⟨j, _, Metric.mem_ball_self (half_pos (hr j)), rfl⟩
  have hFar := eventually_cubicJacobians_near_witness (fun t => coefficients (P t) (lambdaValue t)) hCoeff hU hw
  have hNear (j : Fin 2) : ∀ᶠ t in l, ‖actualFramedCenter (P t) (lambdaValue t) j - witnessSectionCoordinates j‖ < r j / 2 := by
    have h := (hCenters j).eventually (Metric.ball_mem_nhds _ (half_pos (hr j)))
    exact h.mono fun t ht => by simpa only [Metric.mem_ball, dist_eq_norm] using ht
  filter_upwards [hFar, hSmall 0, hSmall 1, hNear 0, hNear 1] with t hFar hS₀ hS₁ hN₀ hN₁
  intro z hz
  obtain ⟨j,q,hq,rfl⟩ := mem_iUnion.mp (hFar hz)
  let c := actualFramedCenter (P t) (lambdaValue t) j
  let x := q - c
  have hq' : ‖q - witnessSectionCoordinates j‖ < r j / 2 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hq
  have hN : ‖c - witnessSectionCoordinates j‖ < r j / 2 := by fin_cases j <;> assumption
  have hn : ‖x‖ < r j := by
    change ‖q - c‖ < r j
    rw [show q - c = (q - witnessSectionCoordinates j) - (c - witnessSectionCoordinates j) by abel]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have hz' : ambientChartParametrization finiteEChart (movingSectionChart (P t) (lambdaValue t) j x) =
      finiteAffineChart q := by
    have hq : c + x = q := by dsimp only [x]; abel
    change finiteAffineChart (c + x) = finiteAffineChart q
    rw [hq]
  have hg := movingSection_projectiveJacobian_implies_gradient (P t) (lambdaValue t) j x (by rw [hz']; exact hz)
  have hx : x = 0 := by
    fin_cases j
    · exact hS₀ x hn hg
    · exact hS₁ x hn hg
  have hqc : q = c := sub_eq_zero.mp hx
  exact ⟨j, by simp [movingSectionAmbientPoint, movingSectionChart, finiteAffineChart, hqc, c]⟩

#print axioms eventually_cubicJacobian_subset_movingSections

end

end MumfordUpstream.CubicAmbientTopology
