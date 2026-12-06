import MumfordUpstream.GaussianIntervalIntersectionDeterminant
import MumfordUpstream.CyclicPeriodIntervalBasis

/-! The norm class obtained from the Gaussian interval determinant. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Matrix Module Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.TwistedPairing
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable (ζ : ℂ) (hζ : ζ^4 = 1)

private abbrev b := CoverType.gaussian

/-- On the Gaussian curve the actual interval determinant (m^6/8)
gives the required rational norm class. -/
theorem gaussianPrimitiveNorm_of_intervalDeterminant (K : Subfield ℂ)
    (z : K) (hz : IsPrimitiveRoot z 4) (hSq : z^2 = -1)
    (hgen : IsPrimitiveRoot ζ 4) (u : Fin 6 → compactPeriodRationalH1 b p hp) (m : ℚ) (hm : m ≠ 0)
    (hdet : (compactPeriodIntervalPairingMatrix b p hp ζ hζ K z u).det = (algebraMap ℚ K m)^6 / 8) :
    ∃ e : Basis (Fin 6) (PrimitiveDeckField b)
        (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).range,
      NegativeDeterminantIsNorm b (compactPrimitiveHermitianGram b p hp ζ hζ e) := by
  have hScale : (-2 : ℚ)*m ≠ 0 := mul_ne_zero (by norm_num) hm
  apply exists_compactPrimitiveNorm_of_intervalDeterminant b p hp ζ hζ K z hgen hz u (-2*m) hScale
  dsimp only
  let σ := primitiveDeckFieldEmbedding b z hz
  have hθ : σ (primitiveDeckImaginary b) = z := primitiveDeckFieldEmbedding_root b z hz
  change (compactPeriodIntervalPairingMatrix b p hp ζ hζ K z u).det =
    (2 * σ (primitiveDeckImaginary b))⁻¹ ^ 6 *
      σ ((algebraMap ℚ (PrimitiveDeckField b) (-2*m))^6 * (primitiveIntervalHermitianMatrix b).det)
  rw [hdet,hθ,gaussian_primitiveIntervalHermitian_det]
  simp only [map_mul,map_pow,map_neg,map_ofNat,map_one,map_div₀,AlgHom.commutes]
  have hz₆ : z^6 = -1 := by
    rw [show 6 = 2*3 by decide,pow_mul,hSq]
    norm_num
  rw [inv_pow,mul_pow,hz₆,mul_neg,mul_one,inv_neg]
  ring

#print axioms gaussianPrimitiveNorm_of_intervalDeterminant

end

end MumfordUpstream.CyclicPeriodCompactCurve
