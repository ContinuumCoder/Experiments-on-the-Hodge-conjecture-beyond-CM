import Mumford.CubicNewtonVertices
import Mumford.NewtonAnalyticIsolation

/-! # Isolation in both moving corrected charts -/

namespace Mumford.CubicPlaneConfiguration

open Mumford.Cubic Mumford.CubicDivisorTransition MvPolynomial Filter
open scoped Topology

noncomputable section

set_option maxHeartbeats 950000

variable (P : PlaneRows ℂ) (lambdaValue : ℂ)
  (h₀ : P.entries 0 2 ≠ 0) (h₁ : P.entries 1 2 ≠ 0)
  (hA : (coefficients P lambdaValue).a5Base ≠ 0)
  (hdet : sectionChartEvaluation P lambdaValue h₀ h₁ hA sectionFrameDeterminant ≠ 0)

/-- On the certified configuration open, the corrected equation has an
isolated critical point at the origin in each of the two moving charts. -/
theorem actualFramedEquation_isolated_on_open
    (hOpen : NewtonFaceFamily.fieldPoint (framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet) ∈
      configurationNewtonFaces.principalOpen) (j : Fin 2) :
    ∃ D : Fin 4 → BranchPolynomial ℂ, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
      let E := X .z ^ 2 + rename branchToNewton
        (branchCorrection D (actualFramedBranchEquation P lambdaValue h₀ h₁ hA hdet j))
      ∀ᶠ x in 𝓝 (0 : NewtonVariable → ℂ), (∀ i, eval x (pderiv i E) = 0) ↔ x = 0 := by
  classical
  let F := configurationNewtonAtPoint P lambdaValue h₀ h₁ hA hdet
  have hCertificate : F.certificate ≠ 0 :=
    (configurationNewtonFaces.fieldPoint_mem_principalOpen (framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet)).mp hOpen
  have hTest : F.cubic j ≠ 0 ∧ QuarticFaceTests (F.constant j) (F.quartic j) :=
    F.quarticFaceTests_of_certificate_ne_zero hCertificate j
  obtain ⟨D,G,hT,hD,hG,hForm⟩ := actualFramedEquation_normalForm_on_open P lambdaValue h₀ h₁ hA hdet hOpen j
  refine ⟨D,hT,hD,?_⟩
  dsimp only
  rw [hForm]
  let E := normalizedLocalPolynomial (F.cubic j) (F.constant j) (F.quartic j) + G
  have hc (i : NewtonVariable) : ∃ n : ℕ, Finsupp.single i n ∈ E.support := by
    refine ⟨axisVertexDegree i, mem_support_iff.mpr ?_⟩
    change (normalizedLocalPolynomial _ _ _ + G).coeff _ ≠ 0
    rw [normalized_with_remainder_axis_coefficient _ _ _ _ hG i]
    exact axisVertexCoefficient_ne_zero hTest.2 i
  have hforward := eventually_only_origin_critical_of_newton E hc (by
    intro w hw a ha hMin y hy
    obtain ⟨hl, b, hb, hbw⟩ := normalized_with_remainder_support_minimum hw
      (F.cubic j) (F.constant j) (F.quartic j) hTest.1 hTest.2 G hG
    have he : Finsupp.weight w a = newtonMinimum w := le_antisymm (hbw ▸ hMin b hb) (hl a ha)
    rw [he]
    change ∃ i, eval y (pderiv i (weightedHomogeneousComponent w (newtonMinimum w)
      (normalizedLocalPolynomial _ _ _ + G))) ≠ 0
    rw [initial_normalizedLocalPolynomial_add_high_degree (newtonMinimum_supporting hw) _ _ _ _ hG]
    exact compactInitialFace_has_nonzero_partial hTest.1 hTest.2 (newtonMinimum_supporting hw) y hy)
  have hOrigin (i : NewtonVariable) : eval (0 : NewtonVariable → ℂ) (pderiv i E) = 0 := by
    rw [eval_zero, constantCoeff_eq, coeff_pderiv]
    simp only [zero_add]
    let w : NewtonVariable → ℝ := fun _ => 1
    have hMin : NewtonSupportingWeight w 2 := by
      refine ⟨by norm_num, by norm_num [w], by norm_num [w, cubicWeight], by norm_num [w],
        fun _ => by norm_num [w], Or.inl (by norm_num [w])⟩
    have hz := normalized_with_remainder_component_zero_below (s := 1) hMin (by norm_num)
      (F.cubic j) (F.constant j) (F.quartic j) G hG
    have hj := congrArg (fun Q : MvPolynomial NewtonVariable ℂ => Q.coeff (Finsupp.single i 1)) hz
    rw [coeff_weightedHomogeneousComponent, ite_eq_left (by simp [w, Finsupp.weight_single])] at hj
    simpa [E] using hj
  filter_upwards [hforward] with x hx
  exact ⟨hx, fun h => h.symm ▸ hOrigin⟩

#print axioms actualFramedEquation_isolated_on_open

end

end Mumford.CubicPlaneConfiguration
