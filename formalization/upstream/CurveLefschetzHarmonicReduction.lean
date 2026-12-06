import MumfordUpstream.CurveLefschetzFubiniStudyReduction
import OAI.AlgebraicTopology.Kunneth.ProjectiveCupPurity
import OAI.Analysis.HodgeTheory.Decomposition.SmoothHarmonic

/-! The complex Fubini–Study cup map has trivial kernel if multiplication
by the form preserves coclosedness on harmonic forms and has trivial
kernel on smooth degree-three forms. -/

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
set_option maxHeartbeats 2200000

theorem fubiniStudyCupInjective_of_harmonicWedge
    (hδ : ∀ (X : Variety), X.complexDimension = 4 →
      ∀ [MeasurableSpace X.analyticSpace] [BorelSpace X.analyticSpace]
        (a : ProjectiveSmoothHarmonics X 2),
        projectiveCodifferential X 4 (manifoldWedge (p := 3) (q := 2) a.val (fubiniStudyClosedForm X).val) = 0)
    (hW : ∀ (X : Variety), X.complexDimension = 4 →
      ∀ (a : SmoothManifoldForm X.analyticModel X.analyticSpace 3),
        manifoldWedge a (fubiniStudyClosedForm X).val = 0 → a = 0) :
    FubiniStudyCupInjectiveFourfold := by
  intro X hX
  let : MeasurableSpace X.analyticSpace := borel X.analyticSpace
  let : BorelSpace X.analyticSpace := ⟨rfl⟩
  let w := fubiniStudyClosedForm X
  let ℓ := (singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace) 3 2).flip
    (projectiveFormBettiClass X 2 w)
  change Function.Injective ℓ
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro a ha
  change ℓ a = 0 at ha
  have hClass : Function.Surjective (projectiveFormBettiClass X 3) :=
    (X.deRhamBettiIso 3).toLinearEquiv.surjective.comp
      (manifoldDeRhamFormClass_surjective X.analyticModel X.analyticSpace 3)
  obtain ⟨u, rfl⟩ := hClass a
  obtain ⟨v, hd, hc, ξ, hξ⟩ := exists_projective_harmonic_representative X 2 u.val u.property
  let vH : ProjectiveSmoothHarmonics X 2 := ⟨v, (projectivePositiveLaplacian_eq_zero_iff X 2 v).mpr ⟨hd, hc⟩⟩
  let t := projectiveHarmonicToClosed X 2 vH
  have htu : projectiveFormBettiClass X 3 u = projectiveFormBettiClass X 3 t := by
    apply congrArg (X.deRhamBettiIso 3).hom
    apply (manifoldDeRhamFormClass_eq_iff X.analyticModel X.analyticSpace 3 u t).mpr
    refine ⟨ξ, ?_⟩
    change SmoothManifoldForm.d ξ = u.val - v
    rw [hξ]
    abel
  have hZero : projectiveFormBettiClass X 5 (closedManifoldWedge t w) = 0 :=
    (projectiveFormBettiClass_wedge X t w).trans ((congrArg ℓ htu).symm.trans ha)
  have hExact : X.deRhamClass 5 (closedManifoldWedge t w) = X.deRhamClass 5 0 := by
    apply (X.deRhamBettiIso 5).toLinearEquiv.injective
    change projectiveFormBettiClass X 5 (closedManifoldWedge t w) = (X.deRhamBettiIso 5).hom (X.deRhamClass 5 0)
    rw [hZero, map_zero, map_zero]
  obtain ⟨β, hβ⟩ := (manifoldDeRhamFormClass_eq_iff X.analyticModel X.analyticSpace 5 _ _).mp hExact
  change SmoothManifoldForm.d β = manifoldWedge (p := 3) (q := 2) v w.val - 0 at hβ
  rw [sub_zero] at hβ
  have hZeroForm : manifoldWedge v w.val = 0 :=
    exact_coclosed_eq_zero X 4 _ β hβ (hδ X hX vH)
  have htv : t = 0 := Subtype.ext (hW X hX v hZeroForm)
  change projectiveFormBettiClass X 3 u = 0
  rw [htu, htv]
  unfold projectiveFormBettiClass
  rw [map_zero, map_zero]

#print axioms fubiniStudyCupInjective_of_harmonicWedge

end
end Mumford.Betti
