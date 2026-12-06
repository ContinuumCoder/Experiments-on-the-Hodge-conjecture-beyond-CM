import MumfordUpstream.NativePureHarmonicClass
import MumfordUpstream.PrimitiveMiddleFourClassScaling
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.AmpleChernPositive

/-! The degree-four primitive pairing criterion is transported to
an arbitrary ample Chern class through an actual reembedding. -/

namespace Mumford.Betti

open OAI.AlgebraicGeometry.AbelianModuli
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic.ChernClasses
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.PositiveBettiConjugation.CM.Construction
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.Decomposition.CM.Abelian
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000

/-- An actual Fubini–Study result on every projective embedding gives
the same primitive pairing criterion for any ample line bundle. -/
theorem primitiveMiddleFour_ample_of_fubiniStudy
    (h : ∀ (X : Variety) (hX : X.complexDimension = 4),
      PrimitiveMiddleHodgeRiemannFour X hX (fubiniStudyClassQ X))
    (X : Variety) (hX : X.complexDimension = 4)
    (L : HilbertConstruction.Line.Bundles.LineBundle X.carrier) (hL : L.IsAmple) :
    PrimitiveMiddleHodgeRiemannFour X hX (lineBundleChernClass X.presentation L) := by
  obtain ⟨d, hd, Q, hQ⟩ := AmpleChernPositive.ample_fubiniStudy_multiple X L hL
  let W := AmpleChernPositive.reembeddedVariety X Q
  have hW : W.complexDimension = 4 := hX
  have hWPrim := h W hW
  let c := lineBundleChernClass X.presentation L
  apply (primitiveMiddleHodgeRiemannFour_nsmul hX c d (Nat.ne_of_gt hd)).mp
  intro i z hz hp hpair
  have hzW : z ∈ hodgePiece W.presentation 4 i := by
    have hx := (hodgePiece_mem_iff_native X 4 i z).mp hz
    exact (hodgePiece_mem_iff_native W 4 i z).mpr hx
  apply hWPrim i z hzW
  · rw [hQ]
    exact hp
  · have hconj : bettiConjugation W.presentation 4 z = bettiConjugation X.presentation 4 z := by
      rw [projectiveBettiConjugation_eq_native W 3 z,
        projectiveBettiConjugation_eq_native X 3 z]
      rfl
    rw [hconj]
    exact hpair

#print axioms primitiveMiddleFour_ample_of_fubiniStudy

end
end Mumford.Betti
