import MumfordUpstream.CubicAlgebraicDivisorGlobal
import OAI.NumberTheory.PiExponent.Geometry.ProjectiveLineReciprocal

/-! The glued cubic and its ambient scheme project onto the actual
projective line of reciprocal base coordinates. -/

namespace MumfordUpstream.CubicAlgebraicBaseProjection

open AlgebraicGeometry CategoryTheory Limits
open CubicAlgebraicAmbient CubicAlgebraicDivisorGlobal CubicProjectiveBaseTransition
open Mumford.CubicDivisorTransition
open OAI.PiExponent.ProjectiveLine

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

set_option maxHeartbeats 425000

/-- On the infinity chart the Laurent overlap parameter equals (k=e/a).
On the other chart the base coordinate is (h=1/k). -/
def baseCoordinateChart (b : Bool) : affineBaseModel ⟶ projectiveLine ℂ :=
  projectiveStructure chartBase ≫ chartMap ℂ (!b)

private abbrev overlapStructure : puncturedBaseModel ⟶ Spec (.of overlapBase) :=
  projectiveStructure overlapBase

private theorem overlapToInfinity_base :
    overlapToInfinity ≫ projectiveStructure chartBase = overlapStructure ≫ zeroChartOverlap ℂ :=
  coefficientProjectiveMap_over _

private theorem overlapToFinite_base :
    overlapToFinite ≫ projectiveStructure chartBase = overlapStructure ≫ infinityChartOverlap ℂ := by
  rw [overlapToFinite, infinityChartOverlap_eq, Category.assoc, Category.assoc, overlapToInfinity_base]
  have hI : (coefficientProjectiveIso baseInversion).hom ≫ overlapStructure =
      overlapStructure ≫ laurentInversion ℂ :=
    coefficientProjectiveMap_over _
  rw [← Category.assoc ((coefficientProjectiveIso baseInversion).hom), hI]
  simp only [← Category.assoc, projectiveDiagonalIso_over]

private def overlapToBase : puncturedBaseModel ⟶ projectiveLine ℂ :=
  overlapStructure ≫ zeroChartOverlap ℂ ≫ chartMap ℂ false

private theorem overlapToBase_compatibility (b : Bool) :
    overlapToChart b ≫ baseCoordinateChart b = overlapToBase := by
  cases b
  · change overlapToFinite ≫ projectiveStructure chartBase ≫ chartMap ℂ true = overlapToBase
    rw [← Category.assoc, overlapToFinite_base]
    exact (Category.assoc _ _ _).trans (congrArg (overlapStructure ≫ ·) (reciprocalChart_compatibility ℂ).symm)
  · change overlapToInfinity ≫ projectiveStructure chartBase ≫ chartMap ℂ false = overlapToBase
    rw [← Category.assoc, overlapToInfinity_base]
    exact Category.assoc _ _ _

private def baseCocone : Cocone ambientDiagram :=
  WidePushoutShape.mkCocone overlapToBase baseCoordinateChart overlapToBase_compatibility

/-- The ambient projective-space bundle's algebraic projection onto the
projective line of reciprocal base coordinates. -/
def cubicAmbientProjection : cubicAmbientScheme ⟶ projectiveLine ℂ :=
  colimit.desc ambientDiagram baseCocone

@[reassoc]
theorem cubicAmbientProjection_chart (b : Bool) :
    chartImmersion b ≫ cubicAmbientProjection = baseCoordinateChart b :=
  colimit.ι_desc baseCocone (some b)

def cubicDivisorProjection (A : CubicCoefficients ℂ) : cubicDivisorScheme A ⟶ projectiveLine ℂ :=
  cubicDivisorToAmbient A ≫ cubicAmbientProjection

/-- The projection of the glued compact divisor is the specified
base coordinate on both of its relative projective charts. -/
@[reassoc]
theorem cubicDivisorProjection_chart (A : CubicCoefficients ℂ) (b : Bool) :
    divisorChartImmersion A b ≫ cubicDivisorProjection A =
      CubicAlgebraicDivisorOverlap.chartDivisorInclusion A b ≫ baseCoordinateChart b := by
  unfold cubicDivisorProjection
  rw [← Category.assoc, divisorChart_comm, Category.assoc, cubicAmbientProjection_chart]

#print axioms cubicAmbientProjection_chart
#print axioms cubicDivisorProjection_chart

end

end MumfordUpstream.CubicAlgebraicBaseProjection
