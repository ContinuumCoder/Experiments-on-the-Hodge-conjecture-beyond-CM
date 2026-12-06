import MumfordUpstream.MumfordCyclesBothBranches
import MumfordUpstream.QuaternionFiniteWordBasis
import MumfordUpstream.WeightOneEigenlines

/-! # Cycle witnesses for the original quaternion period

The original Betti comparison is over the rational fixed form. The only
Hodge-circle comparison used from the period is its value at `i`. The
geometric data specify the algebraic correspondences and their Betti action.
-/

namespace Mumford.AbelianPowerHodge

open Module OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM ScalarDescent.CM
open Mumford.HodgeCircle Mumford.ExteriorSquare Mumford.PowerTensorCoordinates
open Mumford.AllPowersPairings Mumford.BalancedInvariants Mumford.SlotInvariants
open Mumford.GeometricCorrespondences Mumford.PairingCycleConstruction
open Mumford.QuaternionTensor Mumford.QuaternionMatrixDescent Mumford.QuaternionSector
open Mumford.QuadraticSemilinearDescent Mumford.Contractions
open scoped MatrixGroups TensorProduct

noncomputable section

set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

private abbrev H1 (A : AbelianVariety) := A.variety.rationalCohomology 1
private abbrev Word := PowerTensorCoordinates.FactorWord

/-- The geometric pairings in the original proof, written over one finite
coefficient field which agrees with the complex arithmetic basis. Each
kernel is an actual rational cycle after allowing the given coefficients.
Its Betti action is the specified independent pairing in the cohomology
of the actual abelian power. -/
structure CubicPairingComparison {ι : Type} [Fintype ι] [LinearOrder ι]
    (A B E : AbelianVariety) (r : ℕ) [LinearOrder (Fin (r + 1) × ι)]
    {J : HodgeOne (abelianPower A r)} (C : CupComparison (abelianPower A r) J)
    (b₀ : Basis ι ℚ (H1 A)) (d : Basis Word ℂ (Complexification (H1 A))) where
  coefficients : IntermediateField ℚ ℂ
  finiteCoefficients : FiniteDimensional ℚ coefficients
  basis : Basis Word coefficients (coefficients ⊗[ℚ] H1 A)
  basisComparison : ∀ w, extendCoefficients coefficients.val (H1 A) (basis w) = d w
  divisors : ∀ n, SlotFactors (Fin (r + 1)) (n + 1) → SlotPerm (Fin 3) (Fin (n + 1)) →
    ∀ j : Fin 5, Fin (n + 1) → coefficients ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1
  correspondence : ∀ n, SlotFactors (Fin (r + 1)) (n + 1) → SlotPerm (Fin 3) (Fin (n + 1)) →
    Correspondence (pairingSource B E n).variety (powerVariety A r) (5 * (n + 1)) (n + 1)
  cycle : ∀ n i σ, coefficients ⊗[ℚ] RationalDimensionCycle
    (correspondence n i σ).product (correspondence n i σ).codimension
  bettiAction : ∀ n i σ, (correspondence n i σ).actionWithCoefficients coefficients (cycle n i σ)
    (pairingClass coefficients B E n σ (divisors n i σ)) =
      returnToBetti C (n + 1) r (powerRationalH1Basis A r b₀) (powerH1Basis A r basis)
        (Pi.single i (pairingMatrix σ))

/-- Write the arithmetic word basis on the original Betti space. -/
def quaternionPeriodBasis {K E : Type*} [Field K] [Field E]
    [Algebra ℚ K] [Algebra ℚ E] [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ K ℂ]
    [FiniteDimensional ℚ K] [FiniteDimensional K E] [Algebra.IsSeparable K E]
    (A : AbelianVariety) (g : K ≃ₐ[ℚ] K) (T : TensorModule K E →ₛₗ[g.toRingHom] TensorModule K E)
    (hT : Function.Involutive T) (hK : finrank ℚ K = 2) (a : K) (ha : a ≠ 0) (hga : g a = -a)
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (hE : finrank K E = 3) (e : H1 A ≃ₗ[ℚ] fixedVectors g T) :
    Basis Word ℂ (Complexification (H1 A)) :=
  Basis.ofEquivFun ((e.baseChange ℚ ℂ _ _).trans (rationalWordEquiv g T hT hK a ha hga τ hE))

/-- With the rational first cohomology identified with the normalized
quaternion fixed form, the genuine original Weil operator supported at
the split place, and the geometric pairings, the ordinary rational Hodge
conjecture on the actual positive powers follows in either branch. -/
theorem cycles_on_power_of_quaternion_period
    {K E F : Type*} [Field K] [Field E] [Field F]
    [Algebra ℚ K] [Algebra ℚ E] [Algebra ℚ F] [Algebra K E] [Algebra K ℂ] [Algebra F E]
    [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ]
    [FiniteDimensional ℚ K] [FiniteDimensional K E] [Algebra.IsSeparable K E] [Algebra.IsAlgebraic ℚ F]
    {ι : Type} [Fintype ι] [LinearOrder ι]
    (A B E₀ : AbelianVariety) (r : ℕ) [LinearOrder (Fin (r + 1) × ι)]
    (H : HodgeOne A) (J : HodgeOne (abelianPower A r)) (C : CupComparison (abelianPower A r) J)
    (h₁ : H.holomorphic = A.h1Holomorphic) (h₂ : H.antiholomorphic = A.h1Antiholomorphic)
    (j₁ : J.holomorphic = (abelianPower A r).h1Holomorphic) (j₂ : J.antiholomorphic = (abelianPower A r).h1Antiholomorphic)
    (P₀ : CM.Polarization.WeightOnePolarization H) (b₀ : Basis ι ℚ (H1 A))
    (g : K ≃ₐ[ℚ] K) (T : TensorModule K E →ₛₗ[g.toRingHom] TensorModule K E)
    (hT : Function.Involutive T) (hK : finrank ℚ K = 2) (a : K) (ha : a ≠ 0) (hga : g a = -a)
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (hE : finrank K E = 3)
    (e : H1 A ≃ₗ[ℚ] fixedVectors g T)
    (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hLabels : ∀ i x, labels i x = τ i (algebraMap F E x))
    (active : Fin 3) (hReal : ∀ x, (labels active x).im = 0)
    (t : ℂ ≃ₐ[ℚ] ℂ) (hg : g ≠ 1)
    (ht : ∀ x : K, t (algebraMap K ℂ x) = algebraMap K ℂ (g x))
    (htFix : ∀ i (x : F), t (labels i x) = labels i x)
    (values : Fin 3 → ℂ) (hValues : ∀ j, values j ≠ 0) (n : ℂ) (hn : n ≠ 0)
    (hNorm : ∀ (w : TensorModule K E), quadraticOperator t.toRingEquiv values (sectorCoordinates τ w) =
      n • sectorCoordinates τ (T w))
    (W : SL(2, ℂ))
    (hWeil : weightOneAction H (Units.mk0 Complex.I Complex.I_ne_zero) =
      factorwiseAction (singleWordBasis (quaternionPeriodBasis A g T hT hK a ha hga τ hE e)) (oneFactorMatrix active W.val))
    (geometric : CubicPairingComparison A B E₀ r C b₀ (quaternionPeriodBasis A g T hT hK a ha hga τ hE e))
    (p : ℕ) (x : (powerVariety A r).rationalCohomology (p+p))
    (hx : (powerVariety A r).IsRationalHodgeClass p x) :
    ∃ z : RationalDimensionCycle (powerVariety A r) p, (powerVariety A r).rationalCycleClass p z = x := by
  let d := quaternionPeriodBasis A g T hT hK a ha hga τ hE e
  have hCoefficients := exists_quaternion_word_coefficient_action g T hT hK a ha hga τ hE e
    labels hLabels t hg ht htFix values hValues n hn hNorm
  obtain ⟨φ,hScalar,hFactors⟩ := factor_transports_of_quaternion_word_action d (embeddingPermutation labels) hCoefficients
  obtain ⟨q,hTypes⟩ := exists_typed_gauge_of_active_SL2_weil_operator H d active W hWeil
  let L := geometric.coefficients
  let : FiniteDimensional ℚ L := geometric.finiteCoefficients
  let b : Basis Word L (L ⊗[ℚ] H1 A) := geometric.basis
  have hb : ∀ w, extendCoefficients L.val (H1 A) (b w) = d w := geometric.basisComparison
  have hRun := cycles_on_power_of_cubic_factor_transport (K := L) (F := F) (ι := ι)
    L.val A B E₀ r H J C h₁ h₂ j₁ j₂ P₀ b₀ b d hb q active hTypes labels hReal φ hScalar hFactors
  exact hRun geometric.divisors geometric.correspondence geometric.cycle geometric.bettiAction p x hx

#print axioms cycles_on_power_of_quaternion_period

end

end Mumford.AbelianPowerHodge
