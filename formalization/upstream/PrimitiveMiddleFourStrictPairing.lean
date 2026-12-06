import MumfordUpstream.DegreeFourHarmonicPrimitive
import MumfordUpstream.ProjectiveMiddleFiveCoefficients
import MumfordUpstream.ProjectiveMiddleFourCoefficients
import MumfordUpstream.PrimitiveMiddleSignedByDimension
import MumfordUpstream.ProjectiveMiddleStrictTrace
import MumfordUpstream.ProjectiveNormalizedTopFunctional
import MumfordUpstream.PrimitiveMiddleFourAmpleReduction

/-! Nondegeneracy of the primitive middle pairing on a smooth projective fourfold. -/

namespace Mumford.Betti

open CategoryTheory
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerCohomologyFunctional.CM.Construction
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.ProjectivePairing.CM.Abelian
open OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions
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

def primitiveMiddleFourPhase (i : Bidegree 4) : ℂ :=
  (star (rotationCharacter i))⁻¹

theorem primitiveMiddleFourPhase_balanced :
    primitiveMiddleFourPhase ⟨(2,2),rfl⟩ = 1 := by
  norm_num [primitiveMiddleFourPhase, rotationCharacter, pow_two, Complex.I_mul_I]

theorem primitiveMiddleFour_fubiniStudy_strict_trace (X : Variety) (hX : X.complexDimension = 4)
    (i : Bidegree 4) (z : X.complexCohomology 4)
    (hz : z ∈ hodgePiece X.presentation 4 i) (hne : z ≠ 0)
    (hp : singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace) 4 2 z
      (X.rationalCohomologyInclusion 2 (fubiniStudyClassQ X)) = 0) :
    0 < (fubiniStudyBettiFunctional X 3
      (primitiveMiddleFourPhase i • singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace) 4 4 z
        (bettiConjugation X.presentation 4 z))).re := by
  let _ : MeasurableSpace X.analyticSpace := borel _
  let _ : BorelSpace X.analyticSpace := ⟨rfl⟩
  obtain ⟨a, ha, haz⟩ := exists_projective_pure_harmonic_representative X 3 i z hz
  let t := projectiveHarmonicToClosed X 3 a
  let χ := rotationCharacter i
  have hχ : star χ ≠ 0 := fun h => rotationCharacter_ne_zero i
    (by simpa only [star_star, star_zero] using congrArg star h)
  change projectiveFormBettiClass X 4 t = z at haz
  have hCup : singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace) 4 2
      (projectiveFormBettiClass X 4 t) (projectiveFormBettiClass X 2 (fubiniStudyClosedForm X)) = 0 := by
    rw [haz, show projectiveFormBettiClass X 2 (fubiniStudyClosedForm X) =
      X.rationalCohomologyInclusion 2 (fubiniStudyClassQ X) from fubiniStudyClassQ_comparison X]
    exact hp
  have hW := fubiniStudyWedge_degreeFour_eq_zero_of_primitive X a hCup
  have htne : t ≠ 0 := by
    intro ht
    apply hne
    rw [← haz, ht]
    change (X.deRhamBettiIso 4).hom (X.deRhamClass 4 0) = 0
    rw [map_zero, map_zero]
  rw [← haz]
  apply projectiveMiddle_strict_trace_of_signed_coefficients X 3 hX (star χ) hχ t _ htne
  intro x hdim
  let e := chartAt X.analyticModel x
  let he := chart_mem_atlas X.analyticModel x
  let hy := e.map_source (mem_chart_source X.analyticModel x)
  let b := projectiveMetricTopBasis X e he (e x) hy 3 hdim
  have hK := real_metric_twoForm_eq_coframe b _
    (projectiveMetricKahlerCovector_real X e he (e x) hy)
    (projectiveMetricKahlerCovector_metric X e he (e x) hy)
  have hw := metricCoordinate_wedge_four_fubiniStudy_zero X a.val hW e he (e x) hy
  rw [hK] at hw
  exact primitive_middle_signed_blocks (n := 4) (by decide) (by decide) b _ _ χ hw
    (metricCoordinate_pureRotation X 4 i a.val ha e he (e x) hy)
    (metricCoordinate_conjugate X 4 t e he (e x) hy)

theorem primitiveMiddleFour_normalized_pairing (X : Variety) (hX : X.complexDimension = 4) :
    let scale := (fubiniStudyTopDegreeQ X 3 hX.symm)⁻¹
    scale ≠ 0 ∧ ∀ (i : Bidegree 4) (z : X.complexCohomology 4),
      z ∈ hodgePiece X.presentation 4 i → z ≠ 0 →
      singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace) 4 2 z
        (X.rationalCohomologyInclusion 2 (fubiniStudyClassQ X)) = 0 →
      0 < (primitiveMiddleFourPhase i * (scale : ℂ) *
        projectiveComplexPairing X 4 4 (by omega) z (bettiConjugation X.presentation 4 z)).re := by
  let d := fubiniStudyTopDegreeQ X 3 hX.symm
  obtain ⟨hd, c, hc, h⟩ := fubiniStudyTopFunctional_eq_positive_normalized X 3 hX.symm
  refine ⟨inv_ne_zero hd, ?_⟩
  intro i z hz hne hp
  have hTrace := primitiveMiddleFour_fubiniStudy_strict_trace X hX i z hz hne hp
  rw [h, map_smul, smul_eq_mul, projectiveTopEvaluation_cup] at hTrace
  have hre := Complex.mul_re (c : ℂ) (primitiveMiddleFourPhase i * ((d⁻¹ : ℚ) : ℂ) *
    projectiveComplexPairing X 4 4 (by omega) z (bettiConjugation X.presentation 4 z))
  have he : (c : ℂ) * ((d⁻¹ : ℚ) : ℂ) * (primitiveMiddleFourPhase i *
      projectiveComplexPairing X 4 4 (by omega) z (bettiConjugation X.presentation 4 z)) =
    (c : ℂ) * (primitiveMiddleFourPhase i * ((d⁻¹ : ℚ) : ℂ) *
      projectiveComplexPairing X 4 4 (by omega) z (bettiConjugation X.presentation 4 z)) := by ring
  rw [he, hre, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hTrace
  exact (mul_pos_iff_of_pos_left hc).mp hTrace

theorem exists_primitiveMiddleFour_normalized_pairing (X : Variety) (hX : X.complexDimension = 4) :
    ∃ scale : ℚ, scale ≠ 0 ∧ ∀ (i : Bidegree 4) (z : X.complexCohomology 4),
      z ∈ hodgePiece X.presentation 4 i → z ≠ 0 →
      singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace) 4 2 z
        (X.rationalCohomologyInclusion 2 (fubiniStudyClassQ X)) = 0 →
      0 < (primitiveMiddleFourPhase i * (scale : ℂ) *
        projectiveComplexPairing X 4 4 (by omega) z (bettiConjugation X.presentation 4 z)).re :=
  ⟨(fubiniStudyTopDegreeQ X 3 hX.symm)⁻¹, primitiveMiddleFour_normalized_pairing X hX⟩

#print axioms primitiveMiddleFourPhase_balanced
#print axioms primitiveMiddleFour_fubiniStudy_strict_trace
#print axioms primitiveMiddleFour_normalized_pairing
#print axioms exists_primitiveMiddleFour_normalized_pairing

end
end Mumford.Betti
