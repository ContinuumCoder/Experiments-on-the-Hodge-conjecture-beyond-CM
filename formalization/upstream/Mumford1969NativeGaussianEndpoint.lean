import MumfordUpstream.Mumford1969ClassicalEndpoint

/-! From the Tate property of the native interior realization to the
cycles on the conductor-seven Mumford square. -/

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
open scoped MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192

private abbrev gaussian := CoverType.gaussian
private abbrev K := PrimitiveDeckField gaussian

/-- On each certified branch, the negative intersection group is Tate
in its native pure realization outside a finite set of parameters. -/
def CofiniteNativeCubicTate (r : PeriodBranchRestriction) : Prop :=
  ∀ (t : CubicBranchParameter), r.certifies t →
    ∃ bad : Set ℂ, bad.Finite ∧ ∀ c ∉ bad,
      let q := gaussianCubicParameter t.points c
      c ≠ 0 ∧ cubicProjectiveJacobianLocus (cubicCoefficientsAt t.points (c ^ 2)) =
        range (movingSectionAmbientPoint q.rows q.2) ∧
      IsIntegral (cubicDivisorScheme (cubicCoefficientsAt t.points (c ^ 2))) ∧ CubicNativeOddTate q

/-- A nonempty principal open of the full cubic parameter space gives
the cofinite Tate condition in the original Gaussian parameter. -/
theorem exists_cofiniteNativeCubicTate_of_jointOpen
    (d : MvPolynomial CubicBranchParameterIndex ℂ) (hd : d ≠ 0)
    (hTate : ∀ t : CubicBranchParameter, eval t d ≠ 0 → CubicNativeOddTate t.toPlaneParameter) :
    ∃ r : PeriodBranchRestriction, CofiniteNativeCubicTate r := by
  obtain ⟨r,hR⟩ := exists_gaussianCofiniteCubicFibres_of_jointOpen d hd CubicNativeOddTate hTate
  refine ⟨r,fun t ht => ?_⟩
  obtain ⟨bad,hBad,hOutside⟩ := hR t ht
  refine ⟨bad,hBad,fun c hc => ?_⟩
  obtain ⟨hn,_,_,hJ,hI,hNative⟩ := hOutside c hc
  exact ⟨hn,hJ,hI,hNative⟩

/-- The native fibre condition supplies all marked corrections by the
ordinary Leray construction and Hilbert multisections. -/
theorem gaussianBranchCorrections_of_nativeCubicTate
    (r : PeriodBranchRestriction) (hTate : CofiniteNativeCubicTate r) : GaussianBranchCorrections r := by
  intro t hp ht Y hW D
  obtain ⟨bad,hBad,hCubic⟩ := hTate t ht
  obtain ⟨g,hModels⟩ := exists_gaussianPrincipalTateFibreModels_of_nativeInterior Y D hW hp
    genericSmoothnessOverComplexProjectiveLine generalFibreOpenDensity
    smoothComplexSchemeIsReduced MumfordUpstream.PrincipalCurveFibre.dimensionOfDominantSmoothProjectiveCurveFibre
    projectiveSNCIsotopy_proved projectiveBoundaryLocalizationDegreeFive_proved
    rationallyConnectedFourfoldMiddlePolarization bad hBad hCubic
  exact exists_gaussianMarkedCorrections_of_tateFibreModels projectiveBoundaryLocalizationDegreeFive_proved
    degreeFiveConiveauPullback Y hp hW hModels
    (fun {e} he hS hI {c} {F} {Z} D' =>
      exists_gaussianHilbertRealizedSurface Y (g := e) he (c := c) (F := F) (Z := Z) D'
        integralComplexAnalyticOpenPathConnected hW hS hI)

variable {F E : Type}
  [Field F] [NumberField F] [Algebra ℚ F] [NumberField.IsTotallyReal F]
  [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [NumberField K] [NumberField.IsCMField K]
  [Algebra F E] [IsScalarTower ℚ F E] [Algebra K E] [Algebra K ℂ]
  [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ] [FiniteDimensional K E] [Algebra.IsSeparable K E]

/-- The cofinite native condition implies algebraic support for the
sixteen specified Betti classes on the auxiliary product. -/
theorem classicalGaussianSupports_of_nativeCubicTate
    (hE : finrank K E = 3) (r : PeriodBranchRestriction) (hTate : CofiniteNativeCubicTate r)
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (m : MarkedPeriod E) : ClassicalGaussianSupports m τ r :=
  classicalGaussianSupports_of_branchCorrections hE r (gaussianBranchCorrections_of_nativeCubicTate r hTate) τ m

private abbrev σ : K →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ K ℂ
private abbrev H1 (A : AbelianVariety) := A.variety.rationalCohomology 1

/-- The cofinite native condition implies the two exceptional algebraic
cycles on the marked classical conductor-seven Mumford square. -/
theorem exists_mumford_1969_exceptional_basis_of_nativeCubicTate
    {L ι : Type*} [Field L] [CharZero L] [Algebra ℚ L] [Algebra K L] [IsScalarTower ℚ K L]
    [IsAlgClosed L] [IsGalois K L] [Fintype ι]
    (R : PeriodBranchRestriction) (hTate : CofiniteNativeCubicTate R)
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
  exists_mumford_1969_exceptional_basis_of_branchCorrections hE τ realLabels hLabels d hd hτ
    a₀ μ r hr hμ₀ hrSq hPolynomial τC realLabelsC hLabelsC c hc hσ A hA hnonCM ρ op coeff active W
    hRealSplit hCircle hMatrix ⟨R,gaussianBranchCorrections_of_nativeCubicTate R hTate⟩

#print axioms gaussianBranchCorrections_of_nativeCubicTate
#print axioms exists_cofiniteNativeCubicTate_of_jointOpen
#print axioms classicalGaussianSupports_of_nativeCubicTate
#print axioms exists_mumford_1969_exceptional_basis_of_nativeCubicTate

end
end Mumford.MumfordSquare
