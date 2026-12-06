import MumfordUpstream.SNCNeighborhoodCoefficientDescent
import MumfordUpstream.ClosedSNCProjectiveGlobalForms
import MumfordUpstream.AmbientSNCRestriction
import MumfordUpstream.BoundaryLocalizationFromSNC

/-! Degree-five boundary localization from projective smooth forms,
closed Čech descent, and the proper-cover Gysin comparison. -/

namespace Mumford.Coniveau

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open Mumford.Betti
open MumfordUpstream.GaussianWeierstrassGraphComparison
open MumfordUpstream.ClosedProjectiveDeRhamColumn
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase

theorem sncBoundary_neighborhoodDetection {U : CS} (W : Variety) (u : U ⟶ W.toOver)
    (hu : IsOpenImmersion u.left) (D : CompactSNCBoundary W u)
    (a : W.rationalCohomology 5) (ha : ∀ i, pullback (D.inclusion i) 5 a = 0) :
    ∃ O : Opens W.analyticSpace, (range (schemeComplexPoints.map u))ᶜ ⊆ O ∧
      subspaceCohomologyRestriction (ModuleCat.of ℚ ℚ) (TopCat.of W.analyticSpace) O 5 a = 0 := by
  let : IsOpenImmersion u.left := hu
  obtain ⟨β,hβ,z,hz⟩ := D.exists_rationalClassGlobalFormTotalPrimitive 3 a ha
  have hPrimitive := (D.ambientDeRhamRestriction_form 5 β.val).trans hz
  obtain ⟨O,hO,hZero⟩ :=
    D.exists_neighborhood_zero_of_closedFormPrimitive 4 β.val β.property z hPrimitive
  apply D.rationalNeighborhood_of_complexified a
  refine ⟨O,hO,?_⟩
  rw [complexifyClass_of_projective]
  exact hβ ▸ hZero

/-- The degree-five Gysin description for any finite proper cover by
smooth projective fourfolds of a closed support in a projective fivefold. -/
theorem projectiveBoundaryLocalizationDegreeFive_proved :
    ProjectiveBoundaryLocalizationDegreeFive :=
  projectiveBoundaryLocalizationDegreeFive_of_snc
    (projectiveSNCBoundaryLocalizationDegreeFive_of_neighborhoodDetection sncBoundary_neighborhoodDetection)

#print axioms sncBoundary_neighborhoodDetection
#print axioms projectiveBoundaryLocalizationDegreeFive_proved

end
end Mumford.Coniveau
