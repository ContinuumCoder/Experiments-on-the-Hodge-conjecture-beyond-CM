import MumfordUpstream.AmbientBettiComparison
import MumfordUpstream.CubicAmbientHomology
import MumfordUpstream.CubicAmbientSeparation
import MumfordUpstream.CubicRelativePurity

/-! # The degree-five vanishing in the localization sequence of the compact cubic -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open MumfordUpstream.AmbientBettiComparison MumfordUpstream.CubicAmbientSeparation
open MumfordUpstream.CubicRelativePurity

noncomputable section

/-- The ambient projective bundle has trivial fifth cohomology in the actual
derived rational sheaf model of the complement localization sequence. -/
theorem compactAmbientDerivedFive_isZero :
    IsZero (rationalSheafCohomology ambientTop 5 (constantRationalSheaf ambientTop)) :=
  (@rationalDerivedCohomologyIsoBetti ambientTop compactAmbient_t2Space compactAmbient_open_paracompact
    compactAmbient_contractibleOpenBasis 5).isZero_iff.mpr compactAmbientBetti_five_isZero

#print axioms compactAmbientDerivedFive_isZero

end

end MumfordUpstream.CubicAmbientTopology
