import MumfordUpstream.CurveHilbertCoverCompactification
import MumfordUpstream.FiniteEtaleCoverCompactification

namespace MumfordUpstream.CurveProjectiveHilbertFamilies

/-- The finite étale Hilbert multisection has its smooth projective normalization
over the original parameter line, with the original cover as a Cartesian open. -/
theorem compactifyFiniteEtaleCoverOfLine : CompactifyFiniteEtaleCoverOfLine := by
  intro S T j ν hj hT hν hEt
  exact FiniteCoverCompactification.finiteEtaleCoverCompactification j ν

#print axioms compactifyFiniteEtaleCoverOfLine

end MumfordUpstream.CurveProjectiveHilbertFamilies
