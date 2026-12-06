import MumfordUpstream.NativePureHarmonicClass
import MumfordUpstream.PrimitiveWedgeTopKahler
import MumfordUpstream.ProjectiveAnalyticConnected
import MumfordUpstream.ProjectiveKahlerPositiveRayStrict
import MumfordUpstream.ProjectiveMetricWedge
import MumfordUpstream.ProjectiveTopCupDetection
import OAI.AlgebraicTopology.Kunneth.ManifoldWedge

/-! The exact passage from signed tangent coefficients to the
middle-degree complex Betti pairing on the chosen embedding. -/

namespace Mumford.Betti

open CategoryTheory
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerCohomologyFunctional.CM.Construction
open OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.Conjugation.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.CovectorProduct.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerProjective.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.OrthonormalKahlerForm.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.Powers.CM.Construction
open OAI.AlgebraicTopology.Kunneth.ClosedManifoldWedge.Constructions
open OAI.AlgebraicTopology.Kunneth.CovectorWedge.Constructions
open OAI.AlgebraicTopology.Kunneth.ManifoldWedge.Constructions
open OAI.AlgebraicTopology.Kunneth.ProjectiveCupPurity.Constructions
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.Analysis.DifferentialForms.Manifold.Algebra
open OAI.Analysis.DifferentialForms.Manifold.Basic
open OAI.Analysis.DifferentialForms.Manifold.ManifoldDeRham
open OAI.Analysis.HodgeTheory.Decomposition.MetricFiber.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ProjectiveFormMetric.Constructions
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.ProjectivePairing.CM.Abelian

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 9500
set_option maxHeartbeats 3200000

/-- A single nonzero phase for all signed tangent coefficients of a
closed middle-degree form gives a nondegenerate Betti pairing on that form. -/
theorem projectiveMiddle_strict_trace_of_signed_coefficients (X : Variety) (k : ℕ)
    (hX : X.complexDimension = k+1) (ζ : ℂ) (hζ : ζ ≠ 0)
    (a : manifoldClosedForms X.analyticModel X.analyticSpace (k+1))
    (hclip : ∀ x : X.analyticSpace, ∀ (hdim : k+1 = Module.finrank ℂ X.analyticModel),
      let e := chartAt X.analyticModel x
      let he := chart_mem_atlas X.analyticModel x
      let hy := e.map_source (mem_chart_source X.analyticModel x)
      let b := (projectiveMetricTopBasis X e he (e x) hy k hdim).toBasis
      let A := metricCoordinateForm X e he (e x) hy (k+1) (a.val.val.inChart e (e x))
      let AC := metricCoordinateForm X e he (e x) hy (k+1) ((conjugateClosedForm a).val.val.inChart e (e x))
      ∀ σ : Equiv.Perm (Fin ((k+1)+(k+1))),
        σ.sign • AC (fun i => pairedRealBasis b (σ (Fin.natAdd (k+1) i))) =
          ζ * star (A (fun i => pairedRealBasis b (σ (Fin.castAdd (k+1) i)))))
    (ha : a ≠ 0) :
    0 < (fubiniStudyBettiFunctional X k
      (ζ⁻¹ • singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace) (k+1) (k+1)
        (projectiveFormBettiClass X (k+1) a)
        (bettiConjugation X.presentation (k+1) (projectiveFormBettiClass X (k+1) a)))).re := by
  let ac := conjugateClosedForm a
  let t := (ζ⁻¹ : ℂ) • closedManifoldWedge (p := k+1) (q := k+1) a ac
  let F := (X.deRhamBettiIso ((k+1)+(k+1))).hom.hom.comp (X.deRhamClass ((k+1)+(k+1)))
  have hTclass : F t = ζ⁻¹ • singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace)
      (k+1) (k+1) (projectiveFormBettiClass X (k+1) a)
      (bettiConjugation X.presentation (k+1) (projectiveFormBettiClass X (k+1) a)) := by
    change F ((ζ⁻¹ : ℂ) • closedManifoldWedge (p := k+1) (q := k+1) a ac) = _
    rw [map_smul]
    change ζ⁻¹ • projectiveFormBettiClass X ((k+1)+(k+1)) (closedManifoldWedge a ac) = _
    have hw := projectiveFormBettiClass_wedge X a ac
    change projectiveFormBettiClass X ((k+1)+(k+1)) (closedManifoldWedge a ac) =
      singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace) (k+1) (k+1)
        (projectiveFormBettiClass X (k+1) a) (projectiveFormBettiClass X (k+1) ac) at hw
    rw [hw, show projectiveFormBettiClass X (k+1) ac = _ from
      projectiveFormBettiClass_conjugate X k a]
  rw [← hTclass]
  have ha' : a.val ≠ 0 := fun hv => ha (Subtype.ext hv)
  have hdim : k+1 = Module.finrank ℂ X.analyticModel := by
    rw [X.analyticModel_complex_finrank, hX]
  apply projectiveKahlerTop_strict_positive_ray X k hdim (k+1) a.val t ha'
  intro x
  let e := chartAt X.analyticModel x
  let he := chart_mem_atlas X.analyticModel x
  have hx := mem_chart_source X.analyticModel x
  let hy := e.map_source hx
  let b := projectiveMetricTopBasis X e he (e x) hy k hdim
  let A := metricCoordinateForm X e he (e x) hy (k+1) (a.val.val.inChart e (e x))
  let AC := metricCoordinateForm X e he (e x) hy (k+1) (ac.val.val.inChart e (e x))
  obtain ⟨r, hr, hR, hzero⟩ := primitiveMiddleWedge_nonnegative_Kahler_multiple (k+1) b.toBasis
    A AC ζ hζ (hclip x hdim)
  have hκ := real_metric_twoForm_eq_coframe b _
    (projectiveMetricKahlerCovector_real X e he (e x) hy)
    (projectiveMetricKahlerCovector_metric X e he (e x) hy)
  let W := metricCoordinateForm X e he (e x) hy ((k+1)+(k+1)) ((fubiniStudyPower X (k+1)).val.val.inChart e (e x))
  let S := covectorTwoProduct (k+1) (fun _ => coframeKahlerForm b.toBasis)
  have hW : W = S := by
    have hf := metricCoordinateForm_fubiniStudyPower X e he (e x) hy (k+1)
    rw [hκ] at hf
    exact hf
  have hT := metricCoordinateForm_closedWedge_smul X e he (e x) hy (k+1) (k+1) (ζ⁻¹) a ac
  refine ⟨r, hr, ?_, ?_⟩
  · have hWscaled := congrArg (fun u : FormValue (ProjectiveMetricFiber X e he (e x) hy) ((k+1)+(k+1)) => r • u) hW
    have h := hT.trans (hR.trans hWscaled.symm)
    exact h
  · intro hz
    have hA := hzero hz
    have hA' : a.val.val.inChart e (e x) = 0 := by
      apply metricCoordinateForm_injective X e he (e x) hy (k+1)
      exact hA.trans (metricCoordinateForm_zero X e he (e x) hy (k+1)).symm
    rw [← a.val.val.inChart_comp_chartTangentMap e he hx, hA']
    ext v
    rfl

#print axioms projectiveMiddle_strict_trace_of_signed_coefficients

end
end Mumford.Betti
