import MumfordUpstream.MumfordSquarePolarizationClasses

/-! # The Betti class of a split exterior-square operator -/

namespace Mumford.MumfordSquare

open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.ActualDivisorSquare Mumford.ExteriorTensor
open Mumford.ExteriorSquare (HodgeOne CupComparison FactorWord)
open Mumford.ExteriorInvariants Mumford.BalancedInvariants
open Mumford.ExceptionalComparison (SplitMatrix projectorSpan exceptionalBlock)
open Mumford.Contractions (exceptionalProjector extendCoefficients)
open scoped BigOperators TensorProduct

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

variable (K : Type*) [Field K] [Algebra ℚ K] [CharZero K]

/-- Contract a split operator with the product polarization, map through
the two actual exterior powers, and include the middle Künneth tensor in
the cohomology of the scheme product. -/
def squareOperatorComparison (A : AbelianVariety) {idx : Type*} [LinearOrder idx]
    {H : HodgeOne A} (C : CupComparison A H) (b₀ : Module.Basis idx ℚ (A.variety.rationalCohomology 1))
    (b : Module.Basis FactorWord K (extendedH1 K A)) :
    SplitMatrix K →ₗ[K] K ⊗[ℚ] (square A).rationalCohomology 4 :=
  let L := (abelianScalarExterior (K := K) C 2 b₀).toLinearMap
  (squareExternal22OverField K A).comp ((TensorProduct.map L L).comp
    ((MixedDivisorSquare.exteriorPairOfMatrix b).comp
      ((LinearMap.mulLeft K (gramMatrix : FourfoldMatrix K)).comp reindexExteriorLinear)))

theorem squareOperatorComparison_mem_middle (A : AbelianVariety) {idx : Type*} [LinearOrder idx]
    {H : HodgeOne A} (C : CupComparison A H) (b₀ : Module.Basis idx ℚ (A.variety.rationalCohomology 1))
    (b : Module.Basis FactorWord K (extendedH1 K A)) (m : SplitMatrix K) :
    squareOperatorComparison K A C b₀ b m ∈ ((nativeSquareExternal22 A).baseChange K).range := by
  simp only [squareOperatorComparison, squareExternal22OverField, LinearMap.comp_apply]
  exact LinearMap.mem_range_self _ _

/-- On each of the four exterior blocks, the actual coordinate comparison
recovers the original operator paired with the Gram matrix. -/
theorem squareOperatorComparison_bilinear (A : AbelianVariety) {idx : Type*} [LinearOrder idx]
    {H : HodgeOne A} (C : CupComparison A H) (b₀ : Module.Basis idx ℚ (A.variety.rationalCohomology 1))
    (b : Module.Basis FactorWord K (extendedH1 K A)) (m : projectorSpan K) :
    squareBilinearCoordinates K A C b₀ b (squareOperatorComparison K A C b₀ b m.val) =
      (gramMatrix : FourfoldMatrix K) * reindexExterior m.val := by
  let L := abelianScalarExterior (K := K) C 2 b₀
  have hL (z : (⋀[K]^2 (extendedH1 K A)) ⊗[K] (⋀[K]^2 (extendedH1 K A))) :
      TensorProduct.map L.symm.toLinearMap L.symm.toLinearMap
        (TensorProduct.map L.toLinearMap L.toLinearMap z) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  simp only [squareBilinearCoordinates, squareOperatorComparison, LinearMap.comp_apply,
    squareKunneth22OverField_external, LinearMap.mulLeft_apply, reindexExteriorLinear_apply]
  rw [hL, MixedDivisorSquare.exteriorPairMatrix_exteriorPairOfMatrix,
    MixedDivisorSquare.exteriorProjector_transpose]
  obtain ⟨hl, hr⟩ := reindexExterior_projectorSpan_supported m
  have hc := (MixedDivisorSquare.gramMatrix_commutes_exteriorProjector (K := K)).eq.symm
  calc
    _ = ((gramMatrix : FourfoldMatrix K) * (exteriorProjector * reindexExterior m.val)) * exteriorProjector := by
      simp only [← mul_assoc, hc]
    _ = _ := by rw [hl, mul_assoc, hr]

/-- Recover the endomorphism by undoing the actual polarization in middle
Künneth coordinates. The scalar is the one read from the rational divisor. -/
def squarePolarizedOperator (A : AbelianVariety) {idx : Type*} [LinearOrder idx]
    {H : HodgeOne A} (C : CupComparison A H) (b₀ : Module.Basis idx ℚ (A.variety.rationalCohomology 1))
    (b : Module.Basis FactorWord K (extendedH1 K A)) (p : A.variety.rationalCohomology 2) :
    K ⊗[ℚ] (square A).rationalCohomology 4 →ₗ[K] FourfoldMatrix K :=
  ((2 * squarePolarizationScalar K A C b₀ b p) ^ 2)⁻¹ •
    (LinearMap.mulLeft K (gramMatrix : FourfoldMatrix K)).comp (squareBilinearCoordinates K A C b₀ b)

/-- A normalized crossed class recovers its prescribed split operator. -/
theorem squarePolarizedOperator_comparison (A : AbelianVariety) {idx : Type*} [LinearOrder idx]
    {H : HodgeOne A} (C : CupComparison A H) (b₀ : Module.Basis idx ℚ (A.variety.rationalCohomology 1))
    (b : Module.Basis FactorWord K (extendedH1 K A)) (p : A.variety.rationalCohomology 2)
    (hp : 2 * squarePolarizationScalar K A C b₀ b p ≠ 0) (m : projectorSpan K) :
    squarePolarizedOperator K A C b₀ b p ((2 * squarePolarizationScalar K A C b₀ b p) ^ 2 •
      squareOperatorComparison K A C b₀ b m.val) = reindexExterior m.val := by
  let c := (2 * squarePolarizationScalar K A C b₀ b p) ^ 2
  change c⁻¹ • ((gramMatrix : FourfoldMatrix K) *
    squareBilinearCoordinates K A C b₀ b (c • squareOperatorComparison K A C b₀ b m.val)) = _
  rw [map_smul, squareOperatorComparison_bilinear, Matrix.mul_smul, ← mul_assoc, gramMatrix_fourfold_sq,
    one_mul, inv_smul_smul₀ (pow_ne_zero 2 hp)]

/-- The actual middle-cohomology normalization reads the cubic-field
weights directly on the three exceptional projectors. -/
theorem squarePolarizedOperator_cubicClass (A : AbelianVariety) {idx : Type*} [LinearOrder idx]
    {H : HodgeOne A} (C : CupComparison A H) (b₀ : Module.Basis idx ℚ (A.variety.rationalCohomology 1))
    (b : Module.Basis FactorWord K (extendedH1 K A)) (p : A.variety.rationalCohomology 2)
    (hp : 2 * squarePolarizationScalar K A C b₀ b p ≠ 0) (w : Fin 3 → K)
    (z : K ⊗[ℚ] (square A).rationalCohomology 4)
    (hz : ∑ i, w i • ((2 * squarePolarizationScalar K A C b₀ b p) ^ 2 •
      squareOperatorComparison K A C b₀ b (extendCoefficients (exceptionalProjector i))) = z) :
    squarePolarizedOperator K A C b₀ b p z =
      ∑ i, w i • reindexExterior (extendCoefficients (exceptionalProjector i)) := by
  rw [← hz, map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_smul]
  exact congrArg (w i • ·) (squarePolarizedOperator_comparison K A C b₀ b p hp (exceptionalBlock i))

#print axioms squareOperatorComparison_mem_middle
#print axioms squareOperatorComparison_bilinear
#print axioms squarePolarizedOperator_cubicClass

end

end Mumford.MumfordSquare
