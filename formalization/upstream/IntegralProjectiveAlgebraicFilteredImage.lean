import OAI.AlgebraicGeometry.Comparison.Betti.Projective.FilteredImage
import MumfordUpstream.IntegralProjectiveTargetFiltration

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


end

end MumfordUpstream.IntegralProjectiveAlgebraicFilteredImage
