import Mumford.AmbientPointBoundary
import MumfordUpstream.CubicAmbientTopology
import MumfordUpstream.CubicIntersectionBoundary

/-! # The ambient support groups at the two cubic singularities -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Mumford.DerivedOpenSupport MumfordUpstream.CubicProjectiveTopology

noncomputable section

/-- The degree-five direct-image stalk of the actual complement at the singular point. -/
abbrev compactWitnessAmbientPointH5 (i : Fin 2) :=
  ambientComplementPoint ambientComplementInclusion 6 (witnessInclusion (compactWitnessSingularPoint i))

/-- The two actual ambient point maps from support cohomology in degree six. -/
def compactWitnessSupportToAmbientPoints : witnessCohomologyWithSupport 6 →ₗ[ℚ]
    ((i : Fin 2) → compactWitnessAmbientPointH5 i) :=
  LinearMap.pi fun i => (supportCohomologyToAmbientPoint ambientComplementInclusion
    ambientComplementInclusion_isOpenEmbedding 6 (by norm_num) (witnessInclusion (compactWitnessSingularPoint i))).hom

end

end MumfordUpstream.CubicAmbientTopology
