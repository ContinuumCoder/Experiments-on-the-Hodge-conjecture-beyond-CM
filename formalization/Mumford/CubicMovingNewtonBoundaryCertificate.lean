import Mumford.CubicToricWeights
import Mumford.CubicMovingPolynomialNormalForm
import Mumford.CubicMovingIsolation

/-! The local equation along each certified section has a convenient,
fixed compact Newton boundary and is non-degenerate. These are the
hypotheses of the isolated-singularity Whitney criterion. -/

namespace Mumford.CubicPlaneConfiguration

open Filter Topology MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def HasCertifiedCompactNewtonBoundary (E : MvPolynomial NewtonVariable ℂ) : Prop :=
  (∀ i, Finsupp.single i (axisVertexDegree i) ∈ E.support) ∧
  (∀ (w : NewtonVariable → ℝ), (∀ i, 0 < w i) →
    (∀ e ∈ E.support, newtonMinimum w ≤ Finsupp.weight w e) ∧
    (∃ e ∈ E.support, Finsupp.weight w e = newtonMinimum w) ∧
    ∀ x : NewtonVariable → ℂ, (∀ i, x i ≠ 0) →
      ∃ i, eval x (pderiv i (weightedHomogeneousComponent w (newtonMinimum w) E)) ≠ 0) ∧
  ∀ᶠ x : NewtonVariable → ℂ in 𝓝 0,
      (∀ i, eval x (pderiv i E) = 0) ↔ x = 0

theorem normalizedRemainder_has_fixedNewtonBoundary
    (κ δ : ℂ) (q : NewtonAxis → Polynomial ℂ) (hκ : κ ≠ 0) (hTests : QuarticFaceTests δ q)
    (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i) :
    HasCertifiedCompactNewtonBoundary (normalizedLocalPolynomial κ δ q + G) := by
  let E := normalizedLocalPolynomial κ δ q + G
  have hAxis (i : NewtonVariable) : Finsupp.single i (axisVertexDegree i) ∈ E.support := by
    apply mem_support_iff.mpr
    change (normalizedLocalPolynomial _ _ _ + G).coeff _ ≠ 0
    rw [normalized_with_remainder_axis_coefficient _ _ _ _ hG i]
    exact axisVertexCoefficient_ne_zero hTests i
  have hFaces (w : NewtonVariable → ℝ) (hw : ∀ i, 0 < w i) :=
    normalized_with_remainder_support_minimum hw κ δ q hκ hTests G hG
  have hNondeg (w : NewtonVariable → ℝ) (hw : ∀ i, 0 < w i) (x : NewtonVariable → ℂ) (hx : ∀ i, x i ≠ 0) :=
    normalized_positive_face_nondegenerate κ δ q hκ hTests G hG w hw x hx
  refine ⟨hAxis,fun w hw => ⟨(hFaces w hw).1,(hFaces w hw).2,hNondeg w hw⟩,?_⟩
  have hNeigh := eventually_only_origin_critical_of_newton E (fun i => ⟨axisVertexDegree i,hAxis i⟩) (by
    intro w hw d hd hMin x hx
    obtain ⟨a,ha,haMin⟩ := (hFaces w hw).2
    have he : Finsupp.weight w d = newtonMinimum w :=
      le_antisymm (haMin ▸ hMin a ha) ((hFaces w hw).1 d hd)
    rw [he]
    exact hNondeg w hw x hx)
  have hOrigin (i : NewtonVariable) : eval (0 : NewtonVariable → ℂ) (pderiv i E) = 0 := by
    rw [eval_zero, constantCoeff_eq, coeff_pderiv]
    simp only [zero_add]
    let w : NewtonVariable → ℝ := fun _ => 1
    have hMin : NewtonSupportingWeight w 2 := by
      refine ⟨by norm_num, by norm_num [w], by norm_num [w, cubicWeight], by norm_num [w],
        fun _ => by norm_num [w], Or.inl (by norm_num [w])⟩
    have hz := normalized_with_remainder_component_zero_below (s := 1) hMin (by norm_num) κ δ q G hG
    have hj := congrArg (fun Q : MvPolynomial NewtonVariable ℂ => Q.coeff (Finsupp.single i 1)) hz
    rw [coeff_weightedHomogeneousComponent, ite_eq_left (by simp [w, Finsupp.weight_single])] at hj
    simpa [E] using hj
  filter_upwards [hNeigh] with x hx
  exact ⟨hx,fun h => h.symm ▸ hOrigin⟩

theorem certifiedCompactNewtonBoundary_nonzeroScalar
    {E : MvPolynomial NewtonVariable ℂ} {c : ℂ} (h : HasCertifiedCompactNewtonBoundary E)
    (hc : c ≠ 0) : HasCertifiedCompactNewtonBoundary (C c * E) := by
  have hSupport : (C c * E).support = E.support := by
    ext d
    simp only [mem_support_iff, coeff_C_mul, mul_ne_zero_iff]
    exact and_iff_right hc
  obtain ⟨hAxis,hFaces,hOrigin⟩ := h
  refine ⟨?_,fun w hw => ?_,?_⟩
  · simpa only [hSupport] using hAxis
  · obtain ⟨hMin,hAttain,hND⟩ := hFaces w hw
    refine ⟨by simpa only [hSupport],by simpa only [hSupport],fun x hx => ?_⟩
    obtain ⟨i,hi⟩ := hND x hx
    have hh : weightedHomogeneousComponent w (newtonMinimum w) (C c * E) =
        C c * weightedHomogeneousComponent w (newtonMinimum w) E := by
      ext d
      simp only [coeff_weightedHomogeneousComponent, coeff_C_mul]
      split <;> simp
    exact ⟨i, by rw [hh, pderiv_C_mul, map_mul, eval_C]; exact mul_ne_zero hc hi⟩
  · filter_upwards [hOrigin] with x hx
    simpa only [pderiv_C_mul, map_mul, eval_C, mul_eq_zero, hc, false_or] using hx

theorem actualFramedEquation_has_fixedNewtonBoundary
    (P : PlaneRows ℂ) (a : ℂ) (h₀ : P.entries 0 2 ≠ 0) (h₁ : P.entries 1 2 ≠ 0)
    (hA : (coefficients P a).a5Base ≠ 0)
    (hdet : sectionChartEvaluation P a h₀ h₁ hA sectionFrameDeterminant ≠ 0)
    (hOpen : NewtonFaceFamily.fieldPoint (framedConfigurationPoint P a h₀ h₁ hA hdet) ∈
      configurationNewtonFaces.principalOpen) (j : Fin 2) :
    ∃ D : Fin 4 → BranchPolynomial ℂ, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
      HasCertifiedCompactNewtonBoundary (X .z ^ 2 + rename branchToNewton
        (branchCorrection D (actualFramedBranchEquation P a h₀ h₁ hA hdet j))) := by
  let H := configurationNewtonAtPoint P a h₀ h₁ hA hdet
  have hCert : H.certificate ≠ 0 :=
    (configurationNewtonFaces.fieldPoint_mem_principalOpen (framedConfigurationPoint P a h₀ h₁ hA hdet)).mp hOpen
  obtain ⟨hκ,hTests⟩ := H.quarticFaceTests_of_certificate_ne_zero hCert j
  obtain ⟨D,G,hD3,hD,hG,hForm⟩ := actualFramedEquation_normalForm_on_open P a h₀ h₁ hA hdet hOpen j
  refine ⟨D,hD3,hD,?_⟩
  rw [hForm]
  exact normalizedRemainder_has_fixedNewtonBoundary (H.cubic j) (H.constant j) (H.quartic j) hκ hTests G hG

#print axioms actualFramedEquation_has_fixedNewtonBoundary
#print axioms certifiedCompactNewtonBoundary_nonzeroScalar

end
end Mumford.CubicPlaneConfiguration

