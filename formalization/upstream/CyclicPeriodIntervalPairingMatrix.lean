import MumfordUpstream.CyclicPeriodIntersectionDeck

/-! Opposite-character intersection matrices of the actual interval classes. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Matrix Module Mumford.Cubic Mumford.CyclicPeriodField
open scoped TensorProduct Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable (ζ : ℂ) (hζ : ζ^b.coverDegree = 1)
variable (K : Subfield ℂ) (z : K)

private abbrev Q (a : K) := compactPeriodHomologyCharacterProjection K b p hp ζ hζ a

/-- Rows use the inverse character and columns the direct character,
as in the cup pairing after Poincaré duality. -/
def compactPeriodIntervalPairingMatrix (u : Fin 6 → compactPeriodRationalH1 b p hp) :
    Matrix (Fin 6) (Fin 6) K :=
  Matrix.of fun i j => (compactPeriodCurveIntersectionForm b p hp).baseChange K
    (Q b p hp ζ hζ K z⁻¹ ((1 : K) ⊗ₜ[ℚ] u i))
    (Q b p hp ζ hζ K z ((1 : K) ⊗ₜ[ℚ] u j))


end

end MumfordUpstream.CyclicPeriodCompactCurve
