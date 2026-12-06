import MumfordUpstream.CubicWitnessToricBoundary
import MumfordUpstream.CubicCertifiedNeighborhood

/-! The transverse toric charts on every fibre in the certified configuration open. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration

noncomputable section

set_option maxHeartbeats 3500000

/-- On the two actual moving branch charts, the corrected equation has
the same monomial exceptional factors as at the fixed witness. Its
strict transform is transverse to each toric boundary stratum over the center. -/
theorem movingCorrectedEquation_toricEtaleBoundary (q : CertifiedCubicPlaneParameter) (j : Fin 2) :
    ∃ (h₀ : q.val.rows.entries 0 2 ≠ 0) (h₁ : q.val.rows.entries 1 2 ≠ 0)
      (hA : (coefficients q.val.rows q.val.2).a5Base ≠ 0)
      (hdet : sectionChartEvaluation q.val.rows q.val.2 h₀ h₁ hA sectionFrameDeterminant ≠ 0),
      ∃ D : Fin 4 → BranchPolynomial ℂ, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
        let F := X NewtonVariable.z ^ 2 + rename branchToNewton
          (branchCorrection D (actualFramedBranchEquation q.val.rows q.val.2 h₀ h₁ hA hdet j))
        ∀ (a : Fin 29) (y : Fin 5 → ℂ),
          (eval (monomialMap a y) F = extractMonomial a y * eval y (strictPolynomial a F)) ∧
          (monomialMap a y = 0 → eval y (strictPolynomial a F) = 0 →
            EtaleBoundaryCoordinates y (strictPolynomial a F)) := by
  obtain ⟨h₀,h₁,hA,hdet,hOpen⟩ := q.property
  obtain ⟨D,G,hD₀,hD,hG,hForm⟩ := actualFramedEquation_normalForm_on_open
    q.val.rows q.val.2 h₀ h₁ hA hdet hOpen j
  let H := configurationNewtonAtPoint q.val.rows q.val.2 h₀ h₁ hA hdet
  have hCert : H.certificate ≠ 0 := (configurationNewtonFaces.fieldPoint_mem_principalOpen
    (framedConfigurationPoint q.val.rows q.val.2 h₀ h₁ hA hdet)).mp hOpen
  obtain ⟨hκ,hTests⟩ := H.quarticFaceTests_of_certificate_ne_zero hCert j
  refine ⟨h₀,h₁,hA,hdet,D,hD₀,hD,?_⟩
  dsimp only
  change X NewtonVariable.z ^ 2 + rename branchToNewton
    (branchCorrection D (actualFramedBranchEquation q.val.rows q.val.2 h₀ h₁ hA hdet j)) =
      normalizedLocalPolynomial (H.cubic j) (H.constant j) (H.quartic j) + G at hForm
  rw [hForm]
  intro a y
  refine ⟨eval_normalized_eq_extracted_strict (H.cubic j) (H.constant j) (H.quartic j)
    hκ hTests G hG a y,?_⟩
  intro hy hStrict
  obtain ⟨i,hi,hP⟩ := strictPolynomial_transverse_over_origin (H.cubic j) (H.constant j) (H.quartic j)
    hκ hTests G hG a y hy hStrict
  exact etaleBoundaryCoordinates_of_transverse y _ i hi hP

#print axioms movingCorrectedEquation_toricEtaleBoundary

end
end MumfordUpstream.CubicAmbientTopology
