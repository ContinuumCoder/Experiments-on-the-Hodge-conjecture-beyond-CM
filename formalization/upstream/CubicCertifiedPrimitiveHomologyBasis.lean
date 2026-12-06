import MumfordUpstream.CubicCertifiedCompactHomologyRank
import MumfordUpstream.CyclicPeriodBettiCharacterBound
import MumfordUpstream.CyclicPeriodPrimitiveHomologyRank

/-! A basis in the primitive character from the six geometric period paths. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set Module Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- On a certified compact fiber the projected closed paths are a basis of
its primitive inverse character once the Betti upper bound is available. -/
theorem exists_certified_compactPrimitiveHomologyBasis (b : CoverType)
    (K : Subfield ℂ) [Countable K] (z : K) (hz : (z : ℂ) ^ b.coverDegree = 1)
    (hRank : ∀ (p : IncidenceIndex → ℂ) (hp : Function.Injective p),
      finrank ℂ (compactPeriodDeckEigenspace b p hp z hz (z : ℂ)⁻¹) ≤ 6) :
    ∃ (a : Fin 3 → ℂ) (lambdaValue : ℂ) (x : Fin 5 → ℂ) (e : Fin 5 → ℂ),
      let t := fixedBranchSlice a lambdaValue (x + e)
      ∃ hp : Function.Injective t.points,
        t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
        cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) =
          range (movingSectionAmbientPoint t.rows t.gamma) ∧
        ∃ (W : Fin 6 → ClosedPeriodWord b t.points)
          (B : Basis (Fin 6) K (compactPeriodScalarHomologyEigenspace b t.points hp K z z⁻¹ hz)),
          ∀ i, (B i).val = compactPeriodInverseHomologyProjection K b t.points hp z hz
            ((1 : K) ⊗ₜ[ℚ] (W i).singularClass (unbranchedPeriodInclusion b t.points hp)) := by
  obtain ⟨a, lambdaValue, x, e, hp, hC, hJ, W, hInd, hEigen⟩ :=
    exists_certified_independent_compactHomologyCycles b K z hz
  let t := fixedBranchSlice a lambdaValue (x + e)
  let v (i : Fin 6) := compactPeriodInverseHomologyProjection K b t.points hp z hz
    ((1 : K) ⊗ₜ[ℚ] (W i).singularClass (unbranchedPeriodInclusion b t.points hp))
  obtain ⟨B, hB⟩ := exists_compactPeriod_inverseHomologyBasis b t.points hp K z hz v hInd hEigen (hRank t.points hp)
  exact ⟨a, lambdaValue, x, e, hp, hC, hJ, W, B, hB⟩

#print axioms exists_certified_compactPrimitiveHomologyBasis

/-- The six projected geometric periods form a basis on a certified
compact fiber for either cover and every choice of primitive scalar. -/
theorem exists_certified_compactPrimitiveHomologyBasis_of_primitive_root (b : CoverType)
    (K : Subfield ℂ) [Countable K] (z : K) (hζprim : IsPrimitiveRoot (z : ℂ) b.coverDegree) :
    let hz := hζprim.pow_eq_one
    ∃ (a : Fin 3 → ℂ) (lambdaValue : ℂ) (x : Fin 5 → ℂ) (e : Fin 5 → ℂ),
      let t := fixedBranchSlice a lambdaValue (x + e)
      ∃ hp : Function.Injective t.points,
        t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
        cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) =
          range (movingSectionAmbientPoint t.rows t.gamma) ∧
        ∃ (W : Fin 6 → ClosedPeriodWord b t.points)
          (B : Basis (Fin 6) K (compactPeriodScalarHomologyEigenspace b t.points hp K z z⁻¹ hz)),
          ∀ i, (B i).val = compactPeriodInverseHomologyProjection K b t.points hp z hz
            ((1 : K) ⊗ₜ[ℚ] (W i).singularClass (unbranchedPeriodInclusion b t.points hp)) := by
  dsimp only
  apply exists_certified_compactPrimitiveHomologyBasis b K z hζprim.pow_eq_one
  intro p hp
  let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  exact (compactPeriodBetti_primitive_character_rank_bounds b p hp z hζprim.pow_eq_one hζprim).1

#print axioms exists_certified_compactPrimitiveHomologyBasis_of_primitive_root

end

end MumfordUpstream.CubicAmbientTopology
