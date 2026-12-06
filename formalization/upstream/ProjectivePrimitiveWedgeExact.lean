import MumfordUpstream.BettiPushforward
import OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveCurvatureIntegration
import OAI.AlgebraicTopology.Kunneth.ClosedManifoldWedge
import OAI.AlgebraicTopology.Kunneth.ProjectiveCupPurity
import OAI.Analysis.DifferentialForms.Manifold.ClassRepresentatives
import OAI.Analysis.HodgeTheory.Decomposition.SmoothHarmonic

/-! A coclosed Kähler wedge with zero Betti class vanishes as a form. -/

namespace Mumford.Betti

open CategoryTheory
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction
open OAI.AlgebraicTopology.Kunneth.ClosedManifoldWedge.Constructions
open OAI.AlgebraicTopology.Kunneth.ManifoldWedge.Constructions
open OAI.AlgebraicTopology.Kunneth.ProjectiveCupPurity.Constructions
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.Analysis.DifferentialForms.Manifold.Algebra
open OAI.Analysis.DifferentialForms.Manifold.ClassRepresentatives
open OAI.Analysis.HodgeTheory.Decomposition.AdjointAlgebra.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.SmoothHarmonic.Constructions

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4300
set_option maxHeartbeats 1900000

theorem fubiniStudyWedge_eq_zero_of_primitive_and_coclosed (X : Variety)
    [MeasurableSpace X.analyticSpace] [BorelSpace X.analyticSpace]
    (n : ℕ) (a : ProjectiveSmoothHarmonics X n)
    (hδ : projectiveCodifferential X (n+2)
      (manifoldWedge (p := n+1) (q := 2) a.val (fubiniStudyClosedForm X).val) = 0)
    (hCup : singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace) (n+1) 2
      (projectiveFormBettiClass X (n+1) (projectiveHarmonicToClosed X n a))
      (projectiveFormBettiClass X 2 (fubiniStudyClosedForm X)) = 0) :
    manifoldWedge (p := n+1) (q := 2) a.val (fubiniStudyClosedForm X).val = 0 := by
  let t := projectiveHarmonicToClosed X n a
  let w := fubiniStudyClosedForm X
  let b := closedManifoldWedge (p := n+1) (q := 2) t w
  have hZero : projectiveFormBettiClass X (n+3) b = 0 :=
    (projectiveFormBettiClass_wedge X (p := n+1) (q := 2) t w).trans hCup
  have hExact : X.deRhamClass (n+3) b = X.deRhamClass (n+3) 0 := by
    apply (X.deRhamBettiIso (n+3)).toLinearEquiv.injective
    change projectiveFormBettiClass X (n+3) b =
      (X.deRhamBettiIso (n+3)).hom (X.deRhamClass (n+3) 0)
    rw [hZero, map_zero, map_zero]
  obtain ⟨β, hβ⟩ := (manifoldDeRhamFormClass_eq_iff X.analyticModel X.analyticSpace (n+3) _ _).mp hExact
  have hβ' : SmoothManifoldForm.d β = b.val := hβ.trans (sub_zero b.val)
  exact exact_coclosed_eq_zero X (n+2) _ β hβ' hδ

#print axioms fubiniStudyWedge_eq_zero_of_primitive_and_coclosed

end
end Mumford.Betti
