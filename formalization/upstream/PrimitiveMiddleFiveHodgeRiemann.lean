import MumfordUpstream.DegreeFiveHarmonicPrimitive
import MumfordUpstream.ProjectiveMiddleFiveCoefficients
import MumfordUpstream.ProjectiveMiddlePairingByDimension
import MumfordUpstream.PrimitiveMiddleAmpleReduction

/-! Nondegeneracy of the primitive middle pairing on a smooth projective fivefold. -/

namespace Mumford.Betti

open CategoryTheory
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic.ChernClasses
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerProjective.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.OrthonormalKahlerForm.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction
open OAI.AlgebraicTopology.Kunneth.ProjectiveCupPurity.Constructions
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.Analysis.DifferentialForms.Manifold.Algebra
open OAI.Analysis.HodgeTheory.Decomposition.AdjointAlgebra.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.SmoothHarmonic.Constructions

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6200
set_option maxHeartbeats 3200000

theorem primitiveMiddleFive_fubiniStudy (X : Variety) (hX : X.complexDimension = 5) :
    PrimitiveMiddleHodgeRiemannFive X hX (fubiniStudyClassQ X) := by
  intro i z hz hp hpair
  let _ : MeasurableSpace X.analyticSpace := borel _
  let _ : BorelSpace X.analyticSpace := ⟨rfl⟩
  obtain ⟨a, ha, haz⟩ := exists_projective_pure_harmonic_representative X 4 i z hz
  let t := projectiveHarmonicToClosed X 4 a
  let χ := rotationCharacter i
  have hχ : star χ ≠ 0 := fun h => rotationCharacter_ne_zero i
    (by simpa only [star_star, star_zero] using congrArg star h)
  change projectiveFormBettiClass X 5 t = z at haz
  have hCup : singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace) 5 2
      (projectiveFormBettiClass X 5 t) (projectiveFormBettiClass X 2 (fubiniStudyClosedForm X)) = 0 := by
    rw [haz, show projectiveFormBettiClass X 2 (fubiniStudyClosedForm X) =
      X.rationalCohomologyInclusion 2 (fubiniStudyClassQ X) from fubiniStudyClassQ_comparison X]
    exact hp
  have hW := fubiniStudyWedge_degreeFive_eq_zero_of_primitive X a hCup
  have hZero : t = 0 := by
    apply projectiveMiddle_detected_by_signed_coefficients X 4 hX (star χ) hχ t _ _
    · intro x hdim
      let e := chartAt X.analyticModel x
      let he := chart_mem_atlas X.analyticModel x
      let hy := e.map_source (mem_chart_source X.analyticModel x)
      let b := projectiveMetricTopBasis X e he (e x) hy 4 hdim
      have hK := real_metric_twoForm_eq_coframe b _
        (projectiveMetricKahlerCovector_real X e he (e x) hy)
        (projectiveMetricKahlerCovector_metric X e he (e x) hy)
      have hw := metricCoordinate_wedge_fubiniStudy_zero X a.val hW e he (e x) hy
      rw [hK] at hw
      exact primitive_middle_five_signed_blocks b _ _ χ hw
        (metricCoordinate_pureRotation X 5 i a.val ha e he (e x) hy)
        (metricCoordinate_conjugate X 5 t e he (e x) hy)
    · rwa [haz]
  rw [← haz, hZero]
  change (X.deRhamBettiIso 5).hom (X.deRhamClass 5 0) = 0
  rw [map_zero, map_zero]

/-- The primitive pairing criterion for an arbitrary ample Chern class. -/
theorem primitiveMiddleFive_ample (X : Variety) (hX : X.complexDimension = 5)
    (L : LineBundle X.carrier) (hL : L.IsAmple) :
    PrimitiveMiddleHodgeRiemannFive X hX (lineBundleChernClass X.presentation L) :=
  primitiveMiddleFive_ample_of_fubiniStudy primitiveMiddleFive_fubiniStudy X hX L hL

#print axioms primitiveMiddleFive_fubiniStudy
#print axioms primitiveMiddleFive_ample

end
end Mumford.Betti
