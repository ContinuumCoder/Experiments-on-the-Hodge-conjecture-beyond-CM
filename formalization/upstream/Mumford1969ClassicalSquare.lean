import MumfordUpstream.Mumford1969CrossedGeometry
import MumfordUpstream.MumfordNativeFiniteGaloisBasis
import MumfordUpstream.MumfordNativePolarization

/-! # Choosing the coefficient field and polarization in Example 4.1 -/

namespace Mumford.MumfordSquare

open Module OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.AbelianVariety.BettiNumbers.Constructions.ExteriorCohomology
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open WeightOne.CM EmbeddingHodgeType.CM
open HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction (fubiniStudyClassQ)
open Mumford.AbelianPowerHodge Mumford.Contractions
open Mumford.HodgeCircle (oneFactorMatrix weightOneAction)
open Mumford.PowerTensorCoordinates (FactorWord factorwiseAction)
open Mumford.QuaternionHodgeStructure Mumford.QuaternionMatrixDescent
open Mumford.QuadraticSemilinearDescent
open Mumford.ExteriorSquare (geometricCupComparison)
open scoped MatrixGroups TensorProduct

noncomputable section

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

private abbrev H1 (A : AbelianVariety) := A.variety.rationalCohomology 1
private abbrev cup (A : AbelianVariety) := geometricCupComparison A (canonicalH1 A.variety) rfl rfl

variable {F K E : Type} [Field F] [NumberField F] [Algebra ℚ F] [NumberField.IsTotallyReal F]
  [Field K] [NumberField K] [Algebra ℚ K] [NumberField.IsCMField K]
  [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Algebra F E] [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ F E]
  [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ] [FiniteDimensional K E] [Algebra.IsSeparable K E]

variable (hK : finrank ℚ K = 2) (hE : finrank K E = 3) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
  (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hLabels : ∀ i x, labels i x = τ i (algebraMap F E x))
  (b : F) (hb : b ≠ 0) (z : K) (hz : z ≠ 0) (hn : Algebra.norm ℚ z = Algebra.norm ℚ b)
  (a : K) (ha : a ≠ 0) (hga : TraceForm.cmFieldConjugation K a = -a)

local notation "γ" => TraceForm.cmFieldConjugation K
local notation "Q" => cmNormalizedQuaternionTensor τ b z

/-- For the marked non-CM period the positive geometric kernel suffices
to construct the two rational weighted cycles and their basis in the
middle Hodge quotient. The finite Galois field, basis and polarization
used to give the weights are produced inside the proof. -/
theorem exists_cubic_weight_cycles_basis_of_positive_marked_kernel
    (μ : F) (hμ : μ ∉ Set.range (algebraMap ℚ F))
    (A : AbelianVariety) (hnonCM : ¬ A.HasCMH1)
    (e : H1 A ≃ₗ[ℚ] fixedVectors γ Q) (active : Fin 3) (W : SL(2, ℂ))
    (hWeil : weightOneAction (canonicalH1 A.variety) (Units.mk0 Complex.I Complex.I_ne_zero) =
      factorwiseAction (singleWordBasis
        (nativeCorestrictionWordBasis hK hE τ labels hLabels b hb z hz hn a ha hga A e))
        (oneFactorMatrix active W.val))
    (m : MarkedPeriod E) (hη : m.η = -(algebraMap F E b * m.ξ))
    (hKernel : ∃ hA : A.variety.complexDimension = 4,
      HasPositiveMarkedKernel A hA m hK (IsScalarTower.toAlgHom ℚ K ℂ)
        (fun l => (τ l).restrictScalars ℚ)
        (nativeCorestrictionWordBasis hK hE τ labels hLabels b hb z hz hn a ha hga A e)) :
    ∃ (L : FiniteGaloisIntermediateField ℚ (algebraicClosure ℚ ℂ)) (k : L →ₐ[ℚ] ℂ)
      (embeddings : Fin 3 ≃ (F →ₐ[ℚ] L)) (v : Basis FactorWord L (L ⊗[ℚ] H1 A))
      (b₀ : Basis (Fin 8) ℚ (H1 A)),
      (∀ i, labels i = k.comp (embeddings i)) ∧
      (∀ w, Mumford.HodgeCircle.extendCoefficients k (H1 A) (v w) =
        nativeCorestrictionWordBasis hK hE τ labels hLabels b hb z hz hn a ha hga A e w) ∧
      ∃ Z : Fin 2 → RationalDimensionCycle (square A) 2,
        (∀ j, ∑ i, embeddings i (if j = 0 then μ else μ ^ 2) •
          ((2 * squarePolarizationScalar L A (cup A) b₀ v (fubiniStudyClassQ A.variety)) ^ 2 •
            squareOperatorComparison L A (cup A) b₀ v
              (Mumford.Contractions.extendCoefficients (exceptionalProjector i))) =
          (1 : L) ⊗ₜ[ℚ] (square A).rationalCycleClass 2 (Z j)) ∧
        ∃ (hZ : ∀ j, (square A).rationalCycleClass 2 (Z j) ∈ squareMiddleHodgeClasses A)
          (B : Basis (Fin 2) ℚ (squareMiddleExceptionalQuotient A)),
          ∀ j, B j = (squareMiddleDivisorProducts A).mkQ ⟨(square A).rationalCycleClass 2 (Z j), hZ j⟩ := by
  obtain ⟨hA, hKernel⟩ := hKernel
  let d := nativeCorestrictionWordBasis hK hE τ labels hLabels b hb z hz hn a ha hga A e
  obtain ⟨_, hp, hp₀⟩ := fourfold_and_polarization_of_split_words A d
  have h8 : finrank ℚ (H1 A) = 8 := by rw [abelian_h1_finrank, hA]
  let b₀ := Module.finBasisOfFinrankEq ℚ (H1 A) h8
  let b₁ := b₀.reindex Mumford.QuaternionSector.wordEquiv
  obtain ⟨L,k,embeddings,v,hEmbeddings,hv⟩ :=
    exists_native_finite_galois_basis hK hE τ labels hLabels b hb z hz hn a ha hga A e b₁
  refine ⟨L,k,embeddings,v,b₀,hEmbeddings,hv,?_⟩
  have hF : finrank ℚ F = 3 := by
    simpa only [Fintype.card_fin, AlgHom.card] using (Fintype.card_congr labels).symm
  let : LinearOrder (Fin 2 × Fin 8) :=
    LinearOrder.lift' (finProdFinEquiv : Fin 2 × Fin 8 ≃ Fin (2 * 8)) finProdFinEquiv.injective
  exact cubic_weight_cycles_basis_of_positive_marked_kernel hK hE τ labels hLabels b hb z hz hn a ha hga
    k hF embeddings hEmbeddings μ hμ A hA hnonCM e b₀ v hv active W hWeil _ hp hp₀ m hη hKernel

#print axioms exists_cubic_weight_cycles_basis_of_positive_marked_kernel

end

end Mumford.MumfordSquare
