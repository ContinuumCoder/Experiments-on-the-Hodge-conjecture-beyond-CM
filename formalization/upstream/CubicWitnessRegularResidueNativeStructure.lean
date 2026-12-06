import MumfordUpstream.CubicWitnessRegularResidueClosedScalar
import MumfordUpstream.CubicWitnessRegularResidueMorphisms

/-! Identify the closed target written by the Cartier residue with
the analytic cochain complex of the original regular divisor. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace HomologicalComplex
open CubicAlgebraicAmbient MumfordUpstream.AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

def witnessRegularAnalyticResidueNative (q : ℕ) :=
  witnessRegularAnalyticResidue q ≫
    (analyticResidueOrdinaryCoefficientTransport witnessRegularDivisorInclusion q).hom

#print axioms witnessRegularAnalyticResidueNative

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

