import MumfordUpstream.CubicWitnessNativeRegularPoleBoundary

/-! Algebraic supports and exceptional cycles for the marked conductor-seven
Mumford fourfold. -/

namespace Mumford.MumfordSquare

open AlgebraicGeometry CategoryTheory Set Module MvPolynomial
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction (canonicalH1)
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.AbelianVariety.BettiNumbers.Constructions.ExteriorCohomology
open WeightOne.CM EmbeddingDecomposition.CM
open Mumford.Betti Mumford.Cubic Mumford.CyclicPeriodField Mumford.CubicPlaneConfiguration
open Mumford.Coniveau (projectiveBoundaryLocalizationDegreeFive_proved)
open Mumford.QuaternionTriple Mumford.QuaternionHodgeStructure Mumford.QuaternionMatrixDescent
open Mumford.QuadraticSemilinearDescent Mumford.QuaternionTensor Mumford.HodgeCircle
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.CubicAlgebraicDivisorGlobal
open MumfordUpstream.GaussianWeierstrassGraphComparison MumfordUpstream.GaussianCompactCubicChart
open MumfordUpstream.GaussianWeierstrassScheme MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.CubicWitnessFiniteAffineAmbient
open MumfordUpstream.CubicAlgebraicAnalyticEquations (witnessCoefficients)
open scoped MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192

-- The complex embedding of the deck field is part of the period marking.
set_option linter.concreteInstances false

private abbrev gaussian := CoverType.gaussian
private abbrev K := PrimitiveDeckField gaussian

variable {F E : Type}
  [Field F] [NumberField F] [Algebra ℚ F] [NumberField.IsTotallyReal F]
  [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [NumberField.IsCMField K]
  [Algebra F E] [IsScalarTower ℚ F E] [Algebra K E] [Algebra K ℂ]
  [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ] [FiniteDimensional K E] [Algebra.IsSeparable K E]

theorem exists_conductor_seven_gaussian_supports
    (hE : finrank K E = 3) :
    ∃ r : PeriodBranchRestriction, ∀ (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (m : MarkedPeriod E),
      ClassicalGaussianSupports m τ r := by
  obtain ⟨r,hTate⟩ := cofiniteNativeCubicTate_of_certifiedRegularBoundary witnessFilteredRegularPoleBoundary_proved
  exact ⟨r, fun τ m => classicalGaussianSupports_of_nativeCubicTate hE r hTate τ m⟩

private abbrev σ : K →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ K ℂ
private abbrev H1 (A : AbelianVariety) := A.variety.rationalCohomology 1

/-- The two exceptional algebraic cycles on the marked classical conductor-seven
Mumford square, with their classes and quotient basis. -/
theorem exists_conductor_seven_exceptional_basis
    {L ι : Type*} [Field L] [CharZero L] [Algebra ℚ L] [Algebra K L] [IsScalarTower ℚ K L]
    [IsAlgClosed L] [IsGalois K L] [Fintype ι]
    (hE : finrank K E = 3)
    (τ : Fin 3 ≃ (E →ₐ[K] L)) (realLabels : Fin 3 ≃ (F →ₐ[ℚ] L))
    (hLabels : ∀ i x, realLabels i x = τ i (algebraMap F E x))
    (d : L ≃+* L) (hd : ∀ x : K, algebraMap K L (TraceForm.cmFieldConjugation K x) =
      d (algebraMap K L x)) (hτ : ∀ i x, τ i (TraceForm.cmFieldConjugation E x) = d (τ i x))
    (a₀ μ : F) (r : L) (hr : r ≠ 0) (hμ₀ : μ ≠ 0) (hrSq : ∀ i, realLabels i a₀ = r ^ 2)
    (hPolynomial : μ ^ 3 + μ ^ 2 - 2 * μ - 1 = 0)
    (τC : Fin 3 ≃ (E →ₐ[K] ℂ)) (realLabelsC : Fin 3 ≃ (F →ₐ[ℚ] ℂ))
    (hLabelsC : ∀ i x, realLabelsC i x = τC i (algebraMap F E x))
    (c : L →ₐ[K] ℂ) (hc : ∀ i x, τC i x = c (τ i x))
    (hσ : σ (primitiveDeckRoot gaussian) = -Complex.I)
    (A : AbelianVariety) (hA : A.variety.complexDimension = 4) (hnonCM : ¬ A.HasCMH1)
    (ρ : corestrictionTensor τ realLabels a₀ μ r hr hμ₀ hrSq d →+* Module.End ℚ (H1 A))
    (op : ι → corestrictionTensor τ realLabels a₀ μ r hr hμ₀ hrSq d) (coeff : ι → ℂ)
    (active : Fin 3) (W : SL(2, ℂ))
    (hRealSplit : 0 < (realLabelsC active μ).re)
    (hCircle : weightOneAction (canonicalH1 A.variety) (Units.mk0 Complex.I Complex.I_ne_zero) =
      ∑ j, coeff j • (ρ (op j)).baseChange ℂ)
    (hMatrix : (∑ j, coeff j • (conjugateTensorEquiv realLabels a₀ μ r hr hμ₀ hrSq (op j).val).map c) =
      tensorMatrix (oneFactorMatrix active W.val)) :
    Mumford1969ExceptionalBasis hE τC realLabelsC hLabelsC μ hμ₀ A := by
  obtain ⟨R,hTate⟩ := cofiniteNativeCubicTate_of_certifiedRegularBoundary witnessFilteredRegularPoleBoundary_proved
  exact exists_mumford_1969_exceptional_basis_of_nativeCubicTate R hTate hE τ realLabels hLabels d hd hτ
    a₀ μ r hr hμ₀ hrSq hPolynomial τC realLabelsC hLabelsC c hc hσ A hA hnonCM ρ op coeff active W
    hRealSplit hCircle hMatrix

#print axioms exists_conductor_seven_gaussian_supports
#print axioms exists_conductor_seven_exceptional_basis

end
end Mumford.MumfordSquare
