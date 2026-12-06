import MumfordUpstream.ProjectiveKahlerHarmonicWedge
import MumfordUpstream.ProjectiveMiddleFourWedgeComm
import MumfordUpstream.ProjectivePrimitiveWedgeExact

/-! The Kähler wedge of a primitive degree-four harmonic form vanishes. -/

namespace Mumford.Betti

open CategoryTheory
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction
open OAI.AlgebraicTopology.Kunneth.ManifoldWedge.Constructions
open OAI.AlgebraicTopology.Kunneth.ProjectiveCupPurity.Constructions
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.Analysis.HodgeTheory.Decomposition.AdjointAlgebra.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.SmoothHarmonic.Constructions

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000

theorem fubiniStudyWedge_degreeFour_eq_zero_of_primitive (X : Variety)
    [MeasurableSpace X.analyticSpace] [BorelSpace X.analyticSpace]
    (a : ProjectiveSmoothHarmonics X 3)
    (hCup : singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace) 4 2
      (projectiveFormBettiClass X 4 (projectiveHarmonicToClosed X 3 a))
      (projectiveFormBettiClass X 2 (fubiniStudyClosedForm X)) = 0) :
    manifoldWedge (p := 4) (q := 2) a.val (fubiniStudyClosedForm X).val = 0 := by
  apply fubiniStudyWedge_eq_zero_of_primitive_and_coclosed X 3 a _ hCup
  have hH := fubiniStudyLeftWedge_harmonic X 3 a.val a.property
  have hδ := ((projectivePositiveLaplacian_eq_zero_iff X 5 (fubiniStudyLeftWedge X (n := 4) a.val)).mp hH).2
  have he : fubiniStudyLeftWedge X (n := 4) a.val =
      manifoldWedge (p := 4) (q := 2) a.val (fubiniStudyClosedForm X).val := by
    change manifoldWedge (p := 2) (q := 4) (fubiniStudyClosedForm X).val a.val = _
    exact (manifoldWedge_four_two_comm X a.val (fubiniStudyClosedForm X).val).symm
  rw [he] at hδ
  exact hδ

#print axioms fubiniStudyWedge_degreeFour_eq_zero_of_primitive

end
end Mumford.Betti
