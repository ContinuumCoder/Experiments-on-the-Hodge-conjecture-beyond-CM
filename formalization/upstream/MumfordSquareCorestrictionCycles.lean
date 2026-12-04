import MumfordUpstream.MumfordNativeSplitGroup
import MumfordUpstream.MumfordSquareNormalizedCycles

/-! The two original exceptional directions from one marked non-CM
quaternion period and the geometric crossed correspondences. -/

namespace Mumford.MumfordSquare

open Module OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed (abelianProduct)
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.AbelianPowerHodge Mumford.HodgeCircle Mumford.PowerTensorCoordinates
open Mumford.GeometricCorrespondences Mumford.PairingCycleConstruction Mumford.Contractions
open Mumford.QuaternionMatrixDescent Mumford.QuadraticSemilinearDescent
open Mumford.ExteriorSquare (geometricCupComparison)
open scoped MatrixGroups TensorProduct

noncomputable section

set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

private abbrev H1 (A : AbelianVariety) := A.variety.rationalCohomology 1
private abbrev cup (A : AbelianVariety) :=
  geometricCupComparison A (canonicalH1 A.variety) rfl rfl

variable {F K E : Type*} [Field F] [NumberField F] [Algebra ℚ F] [NumberField.IsTotallyReal F]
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

/-- The original period and its one active Weil operator determine the
independent split actions and the coefficient permutation for Example 4.1.
The remaining geometric input is the algebraicity of the crossed classes
on the square. -/
theorem cubic_weight_cycles_of_native_corestriction_of_crossed_classes
    {L : Type*} {ι : Type} [Field L] [Algebra ℚ L] [CharZero L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
    [Fintype ι] [LinearOrder ι] [LinearOrder (Fin 2 × ι)]
    (k : L →ₐ[ℚ] ℂ) (hF : finrank ℚ F = 3) (embeddings : Fin 3 ≃ (F →ₐ[ℚ] L))
    (hEmbeddings : ∀ i, labels i = k.comp (embeddings i))
    (μ : F) (hμ : μ ∉ Set.range (algebraMap ℚ F))
    (A : AbelianVariety) (hnonCM : ¬ A.HasCMH1)
    (e : H1 A ≃ₗ[ℚ] fixedVectors γ Q)
    (b₀ : Basis ι ℚ (H1 A)) (v : Basis FactorWord L (L ⊗[ℚ] H1 A))
    (hv : ∀ w, Mumford.HodgeCircle.extendCoefficients k (H1 A) (v w) =
      nativeCorestrictionWordBasis hK hE τ labels hLabels b hb z hz hn a ha hga A e w)
    (active : Fin 3) (W : SL(2, ℂ))
    (hWeil : weightOneAction (canonicalH1 A.variety) (Units.mk0 Complex.I Complex.I_ne_zero) =
      factorwiseAction (singleWordBasis
        (nativeCorestrictionWordBasis hK hE τ labels hLabels b hb z hz hn a ha hga A e))
        (oneFactorMatrix active W.val))
    (p : A.variety.rationalCohomology 2) (hp : A.variety.IsRationalHodgeClass 1 p) (hp₀ : p ≠ 0)
    (hcycle : ∀ q,
      (2 * squarePolarizationScalar L A (cup A) b₀ v p) ^ 2 •
        squareOperatorComparison L A (cup A) b₀ v (Mumford.Contractions.extendCoefficients (crossedEndomorphism q)) ∈
          coefficientCycleClasses L (square A) 2) :
    ∃ Z : Fin 2 → RationalDimensionCycle (square A) 2,
      (∀ j, ∑ i, embeddings i (if j = 0 then μ else μ ^ 2) •
        ((2 * squarePolarizationScalar L A (cup A) b₀ v p) ^ 2 •
          squareOperatorComparison L A (cup A) b₀ v
            (Mumford.Contractions.extendCoefficients (exceptionalProjector i))) =
        (1 : L) ⊗ₜ[ℚ] (square A).rationalCycleClass 2 (Z j)) ∧
      LinearIndependent ℚ (fun j => (squareDivisorProducts A).mkQ ((square A).rationalCycleClass 2 (Z j))) := by
  let d := nativeCorestrictionWordBasis hK hE τ labels hLabels b hb z hz hn a ha hga A e
  refine cubic_weight_cycles_of_rational_polarization_of_crossed_classes L k F hF embeddings labels hEmbeddings μ hμ
    A (canonicalH1 (abelianProduct A A).variety) rfl rfl rfl rfl (cup A) b₀ v d hv
    (split_factorAction_of_native_corestriction hK hE τ labels hLabels b hb z hz hn a ha hga
      k A hnonCM e b₀ v hv active W hWeil)
    p hp hp₀ ?_ hcycle
  intro σ
  obtain ⟨G, c, _, h⟩ := cmNormalizedQuaternionTensor_word_action hK hE τ labels hLabels b hb z hz hn a ha hga e σ
  exact ⟨G, c, h⟩

#print axioms cubic_weight_cycles_of_native_corestriction_of_crossed_classes

end

end Mumford.MumfordSquare
