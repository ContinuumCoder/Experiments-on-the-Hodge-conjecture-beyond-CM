import MumfordUpstream.AnalyticClosedStructureChange
import MumfordUpstream.CubicWitnessRegularAmbientScheme

/-! The residue construction's closed divisor carries the same complex
structure as the original regular cubic. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open MumfordUpstream.AlgebraicExteriorModuleSheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev i := witnessRegularDivisorInclusion

abbrev witnessRegularResidueClosedMap :=
  closedMapFromComposedStructure Y i.left

abbrev witnessRegularResidueClosedStructureIso :=
  @analyticClosedOrdinaryCanonicalTransport D Y witnessOriginalRegular_isIntegral witnessOriginalRegular_smooth i

#print axioms witnessRegularResidueClosedStructureIso

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

