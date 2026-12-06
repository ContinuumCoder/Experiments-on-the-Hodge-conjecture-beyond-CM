import MumfordUpstream.CyclicPeriodIntervalBasis
import MumfordUpstream.CyclicPeriodGlobalTopologicalMarking
import MumfordUpstream.CyclicPeriodPositiveBranchRotation

/-! The determinant comparison for the primitive Eisenstein eigenspace. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Matrix Module Mumford.Cubic Mumford.CyclicPeriodField

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev b := CoverType.eisenstein

/-- The actual pairing determinant (m^6/3) suffices for the norm
condition on the primitive rational cup pairing. -/
theorem eisensteinPrimitiveNorm_of_intervalDeterminant
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (ζ : ℂ) (hζ : ζ^6 = 1) (hgen : IsPrimitiveRoot ζ 6)
    (K : Subfield ℂ) (z : K) (hz : IsPrimitiveRoot z 6)
    (u : Fin 6 → compactPeriodRationalH1 b p hp) (m : ℚ) (hm : m ≠ 0)
    (hdet : (compactPeriodIntervalPairingMatrix b p hp ζ hζ K z u).det =
      (algebraMap ℚ K m)^6 / 3) :
    ∃ e : Basis (Fin 6) (PrimitiveDeckField b)
        (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).range,
      NegativeDeterminantIsNorm b (compactPrimitiveHermitianGram b p hp ζ hζ e) := by
  have hScale : (2 : ℚ)*m ≠ 0 := mul_ne_zero (by norm_num) hm
  apply exists_compactPrimitiveNorm_of_intervalDeterminant b p hp ζ hζ K z hgen hz u (2*m) hScale
  dsimp only
  let σ := primitiveDeckFieldEmbedding b z hz
  let θ := σ (primitiveDeckImaginary b)
  have hSq : θ^2 = -(3 : K) := by
    change (σ (primitiveDeckImaginary b))^2 = _
    rw [← map_pow σ,primitiveDeckImaginary_sq]
    simp only [primitiveDeckImaginarySquare,map_ofNat,map_neg]
  have hSix : θ^6 = -(27 : K) := by
    rw [show 6 = 2*3 by decide,pow_mul,hSq]
    norm_num
  change (compactPeriodIntervalPairingMatrix b p hp ζ hζ K z u).det =
    (2 * θ)⁻¹ ^ 6 *
      σ ((algebraMap ℚ (PrimitiveDeckField b) (2*m))^6 * (primitiveIntervalHermitianMatrix b).det)
  rw [hdet,eisenstein_primitiveIntervalHermitian_det]
  simp only [map_mul,map_pow,map_neg,map_ofNat,AlgHom.commutes]
  rw [inv_pow,mul_pow,hSix]
  ring

private abbrev ζ₀ := positivePrimitiveDeckRoot b
private theorem hζ₀ : ζ₀^b.coverDegree = 1 := (positivePrimitiveDeckRoot_isPrimitive b).pow_eq_one

/-- One interval determinant computation on a compact reference
Eisenstein curve gives the norm class at every ordered configuration. -/
theorem eisensteinCompactPrimitiveNorm_of_referenceDeterminant
    (q : IncidenceIndex → ℂ) (hq : Function.Injective q)
    (K : Subfield ℂ) (z : K) (hz : IsPrimitiveRoot z 6)
    (u : Fin 6 → compactPeriodRationalH1 b q hq) (m : ℚ) (hm : m ≠ 0)
    (hdet : (compactPeriodIntervalPairingMatrix b q hq ζ₀ hζ₀ K z u).det =
      (algebraMap ℚ K m)^6 / 3)
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    ∃ e : Basis (Fin 6) (PrimitiveDeckField b)
        (compactPeriodRationalPrimitiveProjector b p hp ζ₀ hζ₀).range,
      NegativeDeterminantIsNorm b (compactPrimitiveHermitianGram b p hp ζ₀ hζ₀ e) := by
  obtain ⟨g,hg⟩ := exists_compactPeriod_deckMarking b p q hp hq
  exact compactPrimitiveHermitianGram_norm_of_marking b p hp ζ₀ hζ₀ hq
    g (hg ζ₀ hζ₀)
    (eisensteinPrimitiveNorm_of_intervalDeterminant q hq ζ₀ hζ₀
      (positivePrimitiveDeckRoot_isPrimitive b) K z hz u m hm hdet)

#print axioms eisensteinPrimitiveNorm_of_intervalDeterminant
#print axioms eisensteinCompactPrimitiveNorm_of_referenceDeterminant

end

end MumfordUpstream.CyclicPeriodCompactCurve
