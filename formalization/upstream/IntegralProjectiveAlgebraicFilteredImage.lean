import OAI.AlgebraicGeometry.Comparison.Betti.Projective.FilteredImage
import OAI.AlgebraicGeometry.Comparison.Betti.Projective.ProjectiveFilteredComponents
import OAI.AlgebraicGeometry.ComplexMultiplication.IntegralComponentPurity
import OAI.AlgebraicTopology.DeRham.Comparison.Projective

/-! The original first algebraic filtration maps to the holomorphic
summand of degree-one Betti cohomology of an integral projective variety. -/

namespace MumfordUpstream.IntegralProjectiveAlgebraicFilteredImage

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.NumberTheory.PadicHodge.GeometricComparison.FilteredComplexAdapter.FormsAdapter

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable (V : IntegralProjectiveVariety)

local instance : IsIntegral V.toOver.left := V.property
local instance : Smooth V.toOver.hom := V.presentation.smooth
local instance : MetrizableSpace (ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints V.toOver) :=
  Projective.IntegrationDerivedClass.projectivePointIntegrationMetrizable V

private abbrev cmp (n : ℕ) :=
  (Smooth.ReferenceCongruence.bettiDownEquiv V.toOver n).toLinearMap.comp
    (Algebraic.Map.algebraicDeRhamBettiMap V.toOver n).hom

private def holomorphicOneIndex : OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions.Bidegree 1 :=
  ⟨(1,0),rfl⟩

private theorem degreeOneFormFiltration_eq_pure :
    ManifoldFormFiltration.Hodge.manifoldFormFiltration V.analyticModel V.analyticSpace 1 1 =
      ManifoldFormFiltration.Hodge.pureFormsInDegree V.analyticModel V.analyticSpace 1 holomorphicOneIndex := by
  unfold ManifoldFormFiltration.Hodge.manifoldFormFiltration
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun hi => ?_
    have he : i = holomorphicOneIndex := by
      apply Subtype.ext
      apply Prod.ext
      · change i.val.1 = 1
        have h := i.property
        omega
      · change i.val.2 = 0
        have h := i.property
        omega
    rw [he]
  · exact le_iSup_of_le holomorphicOneIndex (le_iSup_of_le (show (1 : ℤ) ≤ 1 from le_rfl) le_rfl)

/-- On the integral variety's native Betti group, the original algebraic
first filtration has precisely the holomorphic degree-one image. -/
theorem integralProjectiveBetti_H1_algebraicFilteredImage_eq_pure :
    (filtration66 V.toOver 1 1).map (cmp V 1) = V.pureBettiSubspace 1 0 := by
  ext x
  rw [V.mem_pureBettiSubspace_iff]
  change (∃ a : Algebraic.Sheaves.algebraicDeRham V.toOver 1, a ∈ filtration66 V.toOver 1 1 ∧
      Smooth.ReferenceCongruence.bettiDownEquiv V.toOver 1 (Algebraic.Map.algebraicDeRhamBettiMap V.toOver 1 a) = x) ↔ _
  rw [Projective.FilteredImage.Integration.projective_algebraicFiltration_image_iff, degreeOneFormFiltration_eq_pure]
  constructor
  · rintro ⟨w,hw,he⟩
    exact ⟨w,(OAI.Analysis.DifferentialForms.Manifold.CovectorAction.hasManifoldBidegree_iff_tangentBidegree _).mp hw,he⟩
  · rintro ⟨w,hw,he⟩
    exact ⟨w,(OAI.Analysis.DifferentialForms.Manifold.CovectorAction.hasManifoldBidegree_iff_tangentBidegree _).mpr hw,he⟩

#print axioms integralProjectiveBetti_H1_algebraicFilteredImage_eq_pure

/-- The original projective filtration used for the period integrals
also implies the native holomorphic type on an integral variety. -/
theorem integralProjectiveBetti_H1_targetFiltration_le_pure :
    Target.projectiveBettiHodgeFiltration V.presentation 1 1 ≤ V.pureBettiSubspace 1 0 := by
  intro x hx
  apply ComplexMultiplication.IntegralComponentPurity.integral_presentationPure_implies_pure V 1 0 x
  apply (V.presentation.mem_pureBettiSubspace_iff 1 0 x).mpr
  intro C
  let W := V.presentation.componentVariety C
  obtain ⟨w, hw, he⟩ := (Projective.ProjectiveFilteredComponents.Hodge.projectiveBettiFiltration_mem_iff_components
    V.presentation 1 1 x).mp hx C
  rw [degreeOneFormFiltration_eq_pure W] at hw
  exact (W.mem_pureBettiSubspace_iff 1 0 _).mpr
    ⟨w,(OAI.Analysis.DifferentialForms.Manifold.CovectorAction.hasManifoldBidegree_iff_tangentBidegree _).mp hw,he⟩

#print axioms integralProjectiveBetti_H1_targetFiltration_le_pure

end

end MumfordUpstream.IntegralProjectiveAlgebraicFilteredImage
