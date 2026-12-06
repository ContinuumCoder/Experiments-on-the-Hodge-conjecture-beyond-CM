import MumfordUpstream.CurveLefschetzSquareChart
import MumfordUpstream.ProjectiveKahlerHarmonicWedge
import OAI.AlgebraicTopology.Kunneth.ProjectiveCupPurity

/-! The actual Fubini–Study class squares injectively on degree-two
Betti cohomology of a smooth projective fourfold. -/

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
set_option maxHeartbeats 2500000

def leftFubiniStudyCupSquare (X : Variety) : X.complexCohomology 2 →ₗ[ℂ] X.complexCohomology 6 :=
  let k := projectiveFormBettiClass X 2 (fubiniStudyClosedForm X)
  ((singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace) 2 4) k).comp
    ((singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace) 2 2) k)

theorem leftFubiniStudyCupSquare_injective (X : Variety) (hX : X.complexDimension = 4) :
    Function.Injective (leftFubiniStudyCupSquare X) := by
  let : MeasurableSpace X.analyticSpace := borel X.analyticSpace
  let : BorelSpace X.analyticSpace := ⟨rfl⟩
  let k := fubiniStudyClosedForm X
  let L := leftFubiniStudyCupSquare X
  change Function.Injective L
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro a ha
  change L a = 0 at ha
  have hClass : Function.Surjective (projectiveFormBettiClass X 2) :=
    (X.deRhamBettiIso 2).toLinearEquiv.surjective.comp
      (manifoldDeRhamFormClass_surjective X.analyticModel X.analyticSpace 2)
  obtain ⟨u,rfl⟩ := hClass a
  obtain ⟨v,hd,hδ,ξ,hξ⟩ := exists_projective_harmonic_representative X 1 u.val u.property
  let vH : ProjectiveSmoothHarmonics X 1 :=
    ⟨v,(projectivePositiveLaplacian_eq_zero_iff X 1 v).mpr ⟨hd,hδ⟩⟩
  let t := projectiveHarmonicToClosed X 1 vH
  have ht : projectiveFormBettiClass X 2 u = projectiveFormBettiClass X 2 t := by
    apply congrArg (X.deRhamBettiIso 2).hom
    apply (manifoldDeRhamFormClass_eq_iff X.analyticModel X.analyticSpace 2 u t).mpr
    refine ⟨ξ,?_⟩
    change SmoothManifoldForm.d ξ = u.val - v
    rw [hξ]
    abel
  let w₄ := closedManifoldWedge k t
  let w₆ := closedManifoldWedge k w₄
  have hw : projectiveFormBettiClass X 6 w₆ = L (projectiveFormBettiClass X 2 t) :=
    (projectiveFormBettiClass_wedge X k w₄).trans
      (congrArg ((singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace) 2 4)
        (projectiveFormBettiClass X 2 k)) (projectiveFormBettiClass_wedge X k t))
  have hZero : projectiveFormBettiClass X 6 w₆ = 0 :=
    hw.trans ((congrArg L ht).symm.trans ha)
  have hδ₄ := fubiniStudyLeftWedge_harmonic X 1 v vH.property
  have hδ₆ := fubiniStudyLeftWedge_harmonic X 3 w₄.val hδ₄
  have hClosed : projectiveCodifferential X 5 w₆.val = 0 :=
    (projectivePositiveLaplacian_eq_zero_iff X 5 w₆.val).mp hδ₆ |>.2
  have hExact : X.deRhamClass 6 w₆ = X.deRhamClass 6 0 := by
    apply (X.deRhamBettiIso 6).toLinearEquiv.injective
    change projectiveFormBettiClass X 6 w₆ = (X.deRhamBettiIso 6).hom (X.deRhamClass 6 0)
    rw [hZero,map_zero,map_zero]
  obtain ⟨β,hβ⟩ := (manifoldDeRhamFormClass_eq_iff X.analyticModel X.analyticSpace 6 _ _).mp hExact
  change SmoothManifoldForm.d β = w₆.val - 0 at hβ
  rw [sub_zero] at hβ
  have hz : w₆.val = 0 := exact_coclosed_eq_zero X 5 _ β hβ hClosed
  have hv := fubiniStudyWedgeSquare_zero_imp_zero X hX v hz
  have ht0 : t = 0 := Subtype.ext hv
  change projectiveFormBettiClass X 2 u = 0
  rw [ht,ht0]
  unfold projectiveFormBettiClass
  rw [map_zero,map_zero]

#print axioms leftFubiniStudyCupSquare_injective

end
end Mumford.Betti
