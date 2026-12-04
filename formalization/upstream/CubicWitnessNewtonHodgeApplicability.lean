import MumfordUpstream.CubicNewtonAnalyticGerm
import Mumford.CubicMovingNewtonBoundaryCertificate
import Mumford.CubicComplexWitness

/-! The two witness germs satisfy the polynomial, isolated-singularity
and Newton hypotheses of the local Hodge ideal formula. The same
coordinate changes identify their analytic local-ring equations. -/

namespace MumfordUpstream.CubicAnalyticJets

open Filter MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open scoped Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private def newtonCoordinates : NewtonVariable → Fin 5
  | .z => Fin.last 4
  | .t => 3
  | .p => 0
  | .q => 1
  | .r => 2

/-- A single choice of local analytic coordinates for the two actual
singularities yields convenient, Newton-nondegenerate polynomial
equations with isolated critical points. -/
theorem witnessGerms_HodgeIdealNewtonHypotheses :
    ∃ (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
      (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
      (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0),
      ∀ j : Fin 2, ∃ (D : Fin 4 → BranchPolynomial ℂ)
        (hD : ∀ i, (D i).IsHomogeneous 2) (E : MvPolynomial NewtonVariable ℂ)
        (U : OpenPartialHomeomorph (Coordinates 5) (Coordinates 5)),
        HasCertifiedCompactNewtonBoundary E ∧ 0 ∈ U.source ∧ 0 ∈ U.target ∧
          (U : Coordinates 5 → Coordinates 5) = correctionFive D ∧
          AnalyticAt ℂ (U.symm : Coordinates 5 → Coordinates 5) 0 ∧
          correctionGermPullback D hD (framedChartGerm (witnessRows ℂ) 8 h₀ h₁ hA hdet j) =
            polynomialGerm 5 (rename newtonCoordinates E) := by
  obtain ⟨h₀,h₁,hA,hdet,hOpen⟩ := witness_complex_mem_configurationNewtonOpen
  refine ⟨h₀,h₁,hA,hdet,fun j => ?_⟩
  let H := configurationNewtonAtPoint (witnessRows ℂ) 8 h₀ h₁ hA hdet
  have hCert : H.certificate ≠ 0 :=
    (configurationNewtonFaces.fieldPoint_mem_principalOpen
      (framedConfigurationPoint (witnessRows ℂ) 8 h₀ h₁ hA hdet)).mp hOpen
  obtain ⟨hκ,hTests⟩ := H.quarticFaceTests_of_certificate_ne_zero hCert j
  obtain ⟨D,G,hD,_,hG,hForm⟩ := framedChartGerm_newton_on_open
    (witnessRows ℂ) 8 h₀ h₁ hA hdet hOpen j
  obtain ⟨U,hU₁,hU₂,hU₃,hU₄⟩ := correctionFive_localEquiv D hD
  refine ⟨D,hD,normalizedLocalPolynomial (H.cubic j) (H.constant j) (H.quartic j) + G,
    U,normalizedRemainder_has_fixedNewtonBoundary _ _ _ hκ hTests G hG,hU₁,hU₂,hU₃,hU₄,?_⟩
  exact hForm

#print axioms witnessGerms_HodgeIdealNewtonHypotheses

end
end MumfordUpstream.CubicAnalyticJets
