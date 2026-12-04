import MumfordUpstream.Mumford1969ClassicalCycles
import MumfordUpstream.Mumford1969ClassicalSupportAssembly
import MumfordUpstream.GaussianHilbertSurfaceRealization

/-! The classical-input proof for Example 4.1 of Exceptional Hodge
Classes on Mumford Fourfolds. -/

namespace Mumford.MumfordSquare

open Module
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction (canonicalH1)
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.AbelianVariety.BettiNumbers.Constructions.ExteriorCohomology
open WeightOne.CM EmbeddingDecomposition.CM
open Mumford.QuaternionTriple Mumford.QuaternionHodgeStructure Mumford.QuaternionMatrixDescent
open Mumford.QuadraticSemilinearDescent Mumford.QuaternionTensor Mumford.HodgeCircle
open Mumford.Cubic Mumford.CyclicPeriodField
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.GaussianWeierstrassGraphComparison
open scoped MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option maxRecDepth 8192

private abbrev gaussian := CoverType.gaussian
private abbrev K := PrimitiveDeckField gaussian

theorem exists_gaussianBranchCorrections_of_classical_theory (T : Mumford1969ClassicalTheory) :
    ∃ r, GaussianBranchCorrections r :=
  exists_gaussianBranchCorrections_of_realized_surfaces T
    (fun {p} Y hW {g} hg hS hI {c} {F} {Z} D =>
      exists_gaussianHilbertRealizedSurface (p := p) Y (g := g) hg (c := c) (F := F) (Z := Z) D
        T.hilbertPolynomialDimension T.flatSupportDimension T.fibreSpecialization
        T.analyticallyPathConnected hW hS hI)

variable {F E : Type}
  [Field F] [NumberField F] [Algebra ℚ F] [NumberField.IsTotallyReal F]
  [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [NumberField K] [NumberField.IsCMField K]
  [Algebra F E] [IsScalarTower ℚ F E] [Algebra K E] [Algebra K ℂ]
  [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ] [FiniteDimensional K E] [Algebra.IsSeparable K E]

/-- The sixteen specified classes have algebraic curve support on the
auxiliary product itself. The nonempty branch open is also constructed. -/
theorem exists_classicalGaussianSupports_of_classical_theory (T : Mumford1969ClassicalTheory)
    (hE : finrank K E = 3) :
    ∃ r : PeriodBranchRestriction, ∀ (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (m : MarkedPeriod E),
      ClassicalGaussianSupports m τ r := by
  obtain ⟨r,hr⟩ := exists_gaussianBranchCorrections_of_classical_theory T
  exact ⟨r,classicalGaussianSupports_of_branchCorrections T hE r hr⟩

private abbrev σ : K →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ K ℂ
private abbrev H1 (A : AbelianVariety) := A.variety.rationalCohomology 1

/-- For the marked classical conductor-seven datum, the two rational
cycles on the actual Mumford square represent its exceptional projector
combinations and form a basis modulo divisor products. -/
theorem exists_mumford_1969_exceptional_basis_of_classical_theory
    {L ι : Type*} [Field L] [CharZero L] [Algebra ℚ L] [Algebra K L] [IsScalarTower ℚ K L]
    [IsAlgClosed L] [IsGalois K L] [Fintype ι]
    (T : Mumford1969ClassicalTheory)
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
    Mumford1969ExceptionalBasis hE τC realLabelsC hLabelsC μ hμ₀ A :=
  exists_mumford_1969_exceptional_basis_of_branchCorrections T hE τ realLabels hLabels d hd hτ
    a₀ μ r hr hμ₀ hrSq hPolynomial τC realLabelsC hLabelsC c hc hσ A hA hnonCM ρ op coeff active W
    hRealSplit hCircle hMatrix (exists_gaussianBranchCorrections_of_classical_theory T)

#print axioms exists_classicalGaussianSupports_of_classical_theory
#print axioms exists_mumford_1969_exceptional_basis_of_classical_theory

end
end Mumford.MumfordSquare
