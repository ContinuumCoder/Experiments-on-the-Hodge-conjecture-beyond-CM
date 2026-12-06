import MumfordUpstream.ProjectiveKahlerHarmonicWedge
import MumfordUpstream.ProjectiveMiddleWedgeComm
import MumfordUpstream.ProjectivePrimitiveWedgeExact

/-! The Kähler wedge of a primitive degree-five harmonic form vanishes. -/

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

theorem fubiniStudyWedge_degreeFive_eq_zero_of_primitive (X : Variety)
    [MeasurableSpace X.analyticSpace] [BorelSpace X.analyticSpace]
    (a : ProjectiveSmoothHarmonics X 4)
    (hCup : singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace) 5 2
      (projectiveFormBettiClass X 5 (projectiveHarmonicToClosed X 4 a))
      (projectiveFormBettiClass X 2 (fubiniStudyClosedForm X)) = 0) :
    manifoldWedge (p := 5) (q := 2) a.val (fubiniStudyClosedForm X).val = 0 := by
  apply fubiniStudyWedge_eq_zero_of_primitive_and_coclosed X 4 a _ hCup
  have hH := fubiniStudyLeftWedge_harmonic X 4 a.val a.property
  have hδ := ((projectivePositiveLaplacian_eq_zero_iff X 6 (fubiniStudyLeftWedge X (n := 5) a.val)).mp hH).2
  have he : fubiniStudyLeftWedge X (n := 5) a.val =
      manifoldWedge (p := 5) (q := 2) a.val (fubiniStudyClosedForm X).val := by
    change manifoldWedge (p := 2) (q := 5) (fubiniStudyClosedForm X).val a.val = _
    exact (manifoldWedge_five_two_comm X a.val (fubiniStudyClosedForm X).val).symm
  rw [he] at hδ
  exact hδ

#print axioms fubiniStudyWedge_degreeFive_eq_zero_of_primitive

end
end Mumford.Betti
