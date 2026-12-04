import MumfordUpstream.Mumford1969ClassicalTheory

/-! The conductor-seven Mumford square, with the two exceptional
projector combinations and their basis in the quotient by divisors. -/

namespace Mumford.MumfordSquare

open CategoryTheory Module
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.AbelianVariety.BettiNumbers.Constructions.ExteriorCohomology
open WeightOne.CM EmbeddingDecomposition.CM
open HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction (fubiniStudyClassQ)
open Mumford.AbelianProducts Mumford.AbelianPowerHodge Mumford.QuaternionTriple
open Mumford.QuaternionHodgeStructure Mumford.QuaternionMatrixDescent Mumford.QuadraticSemilinearDescent
open Mumford.QuaternionTensor Mumford.HodgeCircle Mumford.Betti Mumford.Contractions
open Mumford.PowerTensorCoordinates (FactorWord)
open Mumford.ExteriorSquare (geometricCupComparison)
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CubicAmbientTopology
open scoped MatrixGroups TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 250000

private abbrev gaussian := CoverType.gaussian
private abbrev K := PrimitiveDeckField gaussian
private abbrev hK := primitiveDeckField_finrank gaussian

variable {F E : Type}
  [Field F] [NumberField F] [Algebra ℚ F] [NumberField.IsTotallyReal F]
  [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [NumberField K] [NumberField.IsCMField K]
  [Algebra F E] [IsScalarTower ℚ F E] [Algebra K E] [Algebra K ℂ]
  [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ] [FiniteDimensional K E] [Algebra.IsSeparable K E]

private abbrev σ : K →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ K ℂ
private abbrev H1 (A : AbelianVariety) := A.variety.rationalCohomology 1
private abbrev cup (A : AbelianVariety) := geometricCupComparison A (canonicalH1 A.variety) rfl rfl

/-- The cycles on the actual square have the prescribed Betti classes,
and generate the middle exceptional quotient over the rationals. -/
def Mumford1969ExceptionalBasis
    (hE : finrank K E = 3) (τC : Fin 3 ≃ (E →ₐ[K] ℂ))
    (realLabelsC : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hLabelsC : ∀ i x, realLabelsC i x = τC i (algebraMap F E x))
    (μ : F) (hμ₀ : μ ≠ 0) (A : AbelianVariety) : Prop :=
  ∃ (z : K) (hz : z ≠ 0) (hn : Algebra.norm ℚ z = Algebra.norm ℚ μ)
    (a : K) (ha : a ≠ 0) (hga : TraceForm.cmFieldConjugation K a = -a)
    (e : H1 A ≃ₗ[ℚ] fixedVectors (TraceForm.cmFieldConjugation K) (cmNormalizedQuaternionTensor τC μ z))
    (M : FiniteGaloisIntermediateField ℚ (algebraicClosure ℚ ℂ)) (k : M →ₐ[ℚ] ℂ)
    (embeddings : Fin 3 ≃ (F →ₐ[ℚ] M)) (v : Basis FactorWord M (M ⊗[ℚ] H1 A))
    (b₀ : Basis (Fin 8) ℚ (H1 A)),
    (∀ i, realLabelsC i = k.comp (embeddings i)) ∧
    (∀ w, Mumford.HodgeCircle.extendCoefficients k (H1 A) (v w) =
      nativeCorestrictionWordBasis hK hE τC realLabelsC hLabelsC μ hμ₀ z hz hn a ha hga A e w) ∧
    ∃ Y : Fin 2 → RationalDimensionCycle (square A) 2,
      (∀ j, ∑ i, embeddings i (if j = 0 then μ else μ ^ 2) •
        ((2 * squarePolarizationScalar M A (cup A) b₀ v (fubiniStudyClassQ A.variety)) ^ 2 •
          squareOperatorComparison M A (cup A) b₀ v
            (Mumford.Contractions.extendCoefficients (exceptionalProjector i))) =
        (1 : M) ⊗ₜ[ℚ] (square A).rationalCycleClass 2 (Y j)) ∧
      ∃ (hY : ∀ j, (square A).rationalCycleClass 2 (Y j) ∈ squareMiddleHodgeClasses A)
        (β : Basis (Fin 2) ℚ (squareMiddleExceptionalQuotient A)),
        ∀ j, β j = (squareMiddleDivisorProducts A).mkQ ⟨(square A).rationalCycleClass 2 (Y j), hY j⟩

theorem exists_mumford_1969_exceptional_basis_of_branchCorrections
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
      tensorMatrix (oneFactorMatrix active W.val))
    (corrections : ∃ R : PeriodBranchRestriction, GaussianBranchCorrections R) :
    Mumford1969ExceptionalBasis hE τC realLabelsC hLabelsC μ hμ₀ A := by
  obtain ⟨R,hR⟩ := corrections
  exact exists_mumford_1969_cycles_basis_of_classical_gaussian_supports hE τ realLabels hLabels d hd hτ a₀ μ r hr
    hμ₀ hrSq hPolynomial τC realLabelsC hLabelsC c hc hσ A hA hnonCM ρ op coeff active W hRealSplit hCircle
    hMatrix R (fun _ m _ _ _ _ => classicalGaussianSupports_of_branchCorrections T hE R hR τC m)

#print axioms exists_mumford_1969_exceptional_basis_of_branchCorrections

end
end Mumford.MumfordSquare
