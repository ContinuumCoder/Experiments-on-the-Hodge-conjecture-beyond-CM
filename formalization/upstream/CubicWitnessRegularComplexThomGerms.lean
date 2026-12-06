import MumfordUpstream.CubicWitnessRegularThomGerms
import MumfordUpstream.RelativeComplexGermFaithful
import MumfordUpstream.NormalChartLogarithmicPositiveBoundary

/-! The positive global Thom class of the actual regular witness divisor
has nonzero germs after literal cochain coefficient change. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MumfordUpstream.RelativeCochainGerms
open MumfordUpstream.ComplexNormalChartCohomology
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.PositiveCohomologyConjugation.CM.Construction
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev X := schemeComplexPointsFunctor.obj Y
private abbrev Z := schemeComplexPointsFunctor.obj D
private abbrev f : Z ⟶ X := schemeComplexPointsFunctor.map witnessRegularDivisorInclusion
private abbrev U := witnessRegularLocalizationOpen
private abbrev P := relativeCohomologyPresheaf (ModuleCat.of ℂ ℂ) X (U : Set X) 2

def witnessRegularComplexThomTopSection : P.obj (op ⊤) :=
  rationalToComplexRelativeCohomology (TopCat.of (⊤ : Opens X))
    (relativeOpenSubspace (U : Set X) (⊤ : Opens X)) 2 witnessRegularThomTopSection

theorem witnessRegularComplexThomTopSection_nonzero_germ (y : Z) :
    P.germ ⊤ (f y) (by trivial) witnessRegularComplexThomTopSection ≠ 0 :=
  rationalToComplexRelativeCohomology_preserves_nonzero_germ X (U : Set X) 2 ⊤ (f y)
    (by trivial) witnessRegularThomTopSection (witnessRegularThomTopSection_nonzero_germ y)

/-- The normal class scaled by the logarithmic meridian factor. -/
def witnessRegularLogarithmicThomTopSection : P.obj (op ⊤) :=
  logarithmicPositiveOrientationFactor • witnessRegularComplexThomTopSection

theorem witnessRegularLogarithmicThomTopSection_nonzero_germ (y : Z) :
    P.germ ⊤ (f y) (by trivial) witnessRegularLogarithmicThomTopSection ≠ 0 := by
  change (P.germ ⊤ (f y) (by trivial)).hom
      (logarithmicPositiveOrientationFactor • witnessRegularComplexThomTopSection) ≠ 0
  rw [map_smul]
  exact smul_ne_zero logarithmicPositiveOrientationFactor_ne_zero
    (witnessRegularComplexThomTopSection_nonzero_germ y)

#print axioms witnessRegularComplexThomTopSection_nonzero_germ
#print axioms witnessRegularLogarithmicThomTopSection_nonzero_germ

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
