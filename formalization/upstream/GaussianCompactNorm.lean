import MumfordUpstream.GaussianReferenceNorm
import MumfordUpstream.CyclicPeriodGlobalTopologicalMarking

/-! Transport of the reference-curve norm to the original Gaussian
compact curve at every ordered smooth branch configuration. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Module Mumford.Cubic Mumford.CyclicPeriodField

noncomputable section

private abbrev b := CoverType.gaussian
private abbrev ζ := positivePrimitiveDeckRoot b
private theorem hζ : ζ^b.coverDegree = 1 := (positivePrimitiveDeckRoot_isPrimitive b).pow_eq_one

/-- For every ordered eight-point Gaussian cover, the negative
determinant of the native primitive cup form is a quadratic norm. -/
theorem exists_gaussianCompactPrimitiveNorm (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    ∃ e : Basis (Fin 6) (PrimitiveDeckField b)
        (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).range,
      NegativeDeterminantIsNorm b (compactPrimitiveHermitianGram b p hp ζ hζ e) := by
  obtain ⟨g,hg⟩ := exists_compactPeriod_deckMarking b p gaussianReferenceBranch
    hp gaussianReferenceBranch_injective
  exact compactPrimitiveHermitianGram_norm_of_marking b p hp ζ hζ gaussianReferenceBranch_injective
    g (hg ζ hζ) exists_gaussianReferencePrimitiveNorm

#print axioms exists_gaussianCompactPrimitiveNorm

end

end MumfordUpstream.CyclicPeriodCompactCurve
