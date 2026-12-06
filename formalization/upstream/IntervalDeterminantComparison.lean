import MumfordUpstream.CyclicPeriodPrimitiveIntervalGram
import MumfordUpstream.TridiagonalDeterminantComparison

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Matrix Module Mumford.Cubic Mumford.CyclicPeriodField

noncomputable section

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
  (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

/-- To obtain the norm class it suffices to compare the determinants
after duality and one nonzero rational scaling. Full equality of the
matrices is unnecessary. -/
theorem compactPrimitiveHermitianGram_norm_of_scaled_determinant
    (v : Basis (Fin 6) (PrimitiveDeckField b) (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).range)
    (c : ℚ) (hc : c ≠ 0)
    (h : (compactPrimitiveHermitianGram b p hp ζ hζ v).det =
      (algebraMap ℚ (PrimitiveDeckField b) c) ^ 6 * ((primitiveIntervalHermitianMatrix b).det)⁻¹) :
    NegativeDeterminantIsNorm b (compactPrimitiveHermitianGram b p hp ζ hζ v) := by
  let D := algebraMap ℚ (PrimitiveDeckField b) c • (primitiveIntervalHermitianMatrix b)ᵀ⁻¹
  have hDet : D.det = (compactPrimitiveHermitianGram b p hp ζ hζ v).det := by
    rw [h]
    simp only [D,det_smul,Fintype.card_fin,det_nonsing_inv,det_transpose,Ring.inverse_eq_inv]
  obtain ⟨a,ha,haD⟩ := (negativeDeterminantIsNorm_rationalScale b _ c hc).mp
    ((negativeDeterminantIsNorm_dual b _).mp (primitiveIntervalHermitian_negativeDetNorm b))
  exact ⟨a,ha,haD.trans (congrArg Neg.neg hDet)⟩

#print axioms compactPrimitiveHermitianGram_norm_of_scaled_determinant

end

end MumfordUpstream.CyclicPeriodCompactCurve
