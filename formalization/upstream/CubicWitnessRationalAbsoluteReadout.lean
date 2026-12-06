import MumfordUpstream.CubicWitnessRegularCoefficientSquare
import MumfordUpstream.AbsoluteRationalBettiNormalization
import MumfordUpstream.AbsoluteRationalTargetJoin

/-! The two canonical rational absolute Betti models agree on the
actual smooth divisor of the reference cubic. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveFiberStalk
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAmbientSeparation
open MumfordUpstream.CubicRegularAmbient MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.AbsoluteRationalBettiNormalization MumfordUpstream.AbsoluteRationalTargetJoin
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

private abbrev D := schemeComplexPointsFunctor.obj witnessOriginalRegularOver

local instance witnessAbsMetric : MetrizableSpace D := by
  let : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  let : MetrizableSpace CompactWitness := witnessInclusion_isClosedEmbedding.isEmbedding.metrizableSpace
  let : MetrizableSpace cubicRegularTop := inferInstanceAs (MetrizableSpace compactWitnessRegularOpen)
  exact witnessOriginalRegularPointHomeomorph.symm.isEmbedding.metrizableSpace

local instance witnessAbsContractible : StronglyLocallyContractibleSpace D :=
  stronglyLocallyContractibleSpace_of_chartedSpace (RegularSmoothness.NativeModel witnessOriginalRegularOver)
    (schemeComplexPoints witnessOriginalRegularOver)

local instance witnessAbsPath : LocallyPathConnectedSpace D :=
  locallyPathConnectedSpace_of_chartedSpace (RegularSmoothness.NativeModel witnessOriginalRegularOver)
    (schemeComplexPoints witnessOriginalRegularOver)

theorem witnessRegularRationalOrdinaryReadout : WitnessRegularRationalOrdinaryReadout := by
  let I := injectiveResolution (constantRationalSheaf D)
  have h := rationalAbsoluteFromNative_eq I (𝟙 D) 4
  exact rationalAbsoluteTargetIso_betti_of D 4 h

#print axioms witnessRegularRationalOrdinaryReadout

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
