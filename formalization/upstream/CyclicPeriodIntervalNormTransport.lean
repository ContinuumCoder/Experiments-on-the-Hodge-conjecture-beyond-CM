import MumfordUpstream.CyclicPeriodGlobalTopologicalMarking
import MumfordUpstream.CyclicPeriodPrimitiveIntervalGram

/-! Verification of a single compact interval Gram matrix supplies the
same determinant norm class at every distinct branch configuration. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Module Mumford.Cubic Mumford.CyclicPeriodField

noncomputable section

theorem compactPrimitiveHermitianGram_norm_of_reference_interval
    (b : CoverType) {q : IncidenceIndex → ℂ} (hq : Function.Injective q)
    (z : ℂ) (hz : z ^ b.coverDegree = 1)
    (h : HasCompactPrimitiveIntervalGram b q hq z hz)
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    ∃ e : Basis (Fin 6) (PrimitiveDeckField b)
      (compactPeriodRationalPrimitiveProjector b p hp z hz).range,
      NegativeDeterminantIsNorm b (compactPrimitiveHermitianGram b p hp z hz e) := by
  obtain ⟨E,hE⟩ := exists_compactPeriod_deckMarking b p q hp hq
  exact compactPrimitiveHermitianGram_norm_of_marked_interval_comparison b p hp z hz hq E (hE z hz) h

#print axioms compactPrimitiveHermitianGram_norm_of_reference_interval

end

end MumfordUpstream.CyclicPeriodCompactCurve
