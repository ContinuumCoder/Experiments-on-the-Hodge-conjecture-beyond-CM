import MumfordUpstream.Mumford1969CyclesFromCurveSupport
import MumfordUpstream.Mumford1969ResolvedCubeSupport

/-! The two rational exceptional cycles from Gysin supports for the
marked words on the product of the five auxiliary curves. -/

namespace Mumford.MumfordSquare

open Module OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open WeightOne.CM EmbeddingDecomposition.CM
open HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction (fubiniStudyClassQ)
open Mumford.AbelianProducts Mumford.AbelianPowerHodge Mumford.QuaternionTriple
open Mumford.QuaternionHodgeStructure Mumford.QuaternionMatrixDescent Mumford.QuadraticSemilinearDescent
open Mumford.HodgeCircle Mumford.Betti Mumford.Contractions
open Mumford.PowerTensorCoordinates (FactorWord factorwiseAction)
open Mumford.ExteriorSquare (geometricCupComparison)
open scoped MatrixGroups TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 250000

variable {F K E : Type} [Field F] [NumberField F] [Algebra ℚ F] [NumberField.IsTotallyReal F]
  [Field K] [NumberField K] [Algebra ℚ K] [NumberField.IsCMField K]
  [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Algebra F E] [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ F E]
  [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ] [FiniteDimensional K E] [Algebra.IsSeparable K E]

private abbrev H1 (A : AbelianVariety) := A.variety.rationalCohomology 1
private abbrev cup (A : AbelianVariety) := geometricCupComparison A (canonicalH1 A.variety) rfl rfl
private abbrev σK : K →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ K ℂ
private abbrev labels (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) : Fin 3 → Emb E := fun i => (τ i).restrictScalars ℚ
private abbrev markedHodge (m : MarkedPeriod E) :=
  hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem
private abbrev ellipticType (hK : finrank ℚ K = 2) := Mumford.QuadraticCompanion.chosenType hK σK

/-- Resolved threefold supports detecting the marked cube through the
middle cup pairing give the two exceptional rational cycle classes of
Example 4.1. The normalized projector and the detecting curve
correspondences are constructed from these data. -/
theorem exists_mumford_1969_cycles_basis_of_resolved_supports
    (hK : finrank ℚ K = 2) (hE : finrank K E = 3) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (realLabels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hLabels : ∀ i x, realLabels i x = τ i (algebraMap F E x))
    (b : F) (hb : b ≠ 0) (z : K) (hz : z ≠ 0) (hn : Algebra.norm ℚ z = Algebra.norm ℚ b)
    (a : K) (ha : a ≠ 0) (hga : TraceForm.cmFieldConjugation K a = -a)
    (μ : F) (hμ : μ ∉ Set.range (algebraMap ℚ F))
    (A : AbelianVariety) (hnonCM : ¬ A.HasCMH1)
    (e : H1 A ≃ₗ[ℚ] fixedVectors (TraceForm.cmFieldConjugation K) (cmNormalizedQuaternionTensor τ b z))
    (m : MarkedPeriod E) (hη : m.η = -(algebraMap F E b * m.ξ)) (active : Fin 3) (W : SL(2, ℂ))
    (hW : weightOneAction (canonicalH1 A.variety) (Units.mk0 Complex.I Complex.I_ne_zero) =
      factorwiseAction (singleWordBasis
        (nativeCorestrictionWordBasis hK hE τ realLabels hLabels b hb z hz hn a ha hga A e))
        (oneFactorMatrix active W.val))
    (hm : m.active = labels τ active) (horient : ∀ i, m.orient (labels τ i) = true)
    (hplus : ∀ x ∈ m.holomorphicAt m.active, W.val.mulVec ![x.1,x.2] = Complex.I • ![x.1,x.2])
    (hminus : ∀ x ∈ m.antiholomorphicAt m.active, W.val.mulVec ![x.1,x.2] = -Complex.I • ![x.1,x.2])
    (B : CMKnownResults.CM.HodgeRealization (markedHodge m))
    (R : CMKnownResults.CM.HodgeRealization (ellipticType hK).hodgeStructure)
    (C : Fin 5 → Variety) (hC : ∀ i, (C i).complexDimension = 1)
    (g : ∀ i, (C i).toOver ⟶ (auxiliaryFactor B.abelianVariety R.abelianVariety i).toOver)
    (n : ℕ) (hdim : 5 + n = 2 * (auxiliaryProduct B.abelianVariety R.abelianVariety).variety.complexDimension)
    (d : Bool × Word → ℂ) (hd : ∀ i, d i ≠ 0)
    (hQ : ∀ (i j : Bool × Word),
      LinearMap.BilinForm.baseChange ℂ (pairingLinear (productOfCurves C) 5 5
        (by rw [productOfCurves_complexDimension C hC]))
        (pulledProjectedWord m B R C g τ (!i.1,i.2))
        (pulledProjectedWord m B R C g τ j) = if i = j then d i else 0)
    {I : Type} [Fintype I] {V : I → Variety} (hV : ∀ i, (V i).complexDimension = 3)
    (f : ∀ i, (V i).toOver ⟶ (productOfCurves C).toOver)
    (hSup : ∀ i : Bool × Word, pulledProjectedWord m B R C g τ i ∈
      ((resolvedThreefoldGysin hV (productOfCurves_complexDimension C hC) f).baseChange ℂ).range) :
    ∃ (M : FiniteGaloisIntermediateField ℚ (algebraicClosure ℚ ℂ)) (k : M →ₐ[ℚ] ℂ)
      (embeddings : Fin 3 ≃ (F →ₐ[ℚ] M)) (v : Basis FactorWord M (M ⊗[ℚ] H1 A))
      (b₀ : Basis (Fin 8) ℚ (H1 A)),
      (∀ i, realLabels i = k.comp (embeddings i)) ∧
      (∀ w, Mumford.HodgeCircle.extendCoefficients k (H1 A) (v w) =
        nativeCorestrictionWordBasis hK hE τ realLabels hLabels b hb z hz hn a ha hga A e w) ∧
      ∃ Y : Fin 2 → RationalDimensionCycle (square A) 2,
        (∀ j, ∑ i, embeddings i (if j = 0 then μ else μ ^ 2) •
          ((2 * squarePolarizationScalar M A (cup A) b₀ v (fubiniStudyClassQ A.variety)) ^ 2 •
            squareOperatorComparison M A (cup A) b₀ v
              (Mumford.Contractions.extendCoefficients (exceptionalProjector i))) =
          (1 : M) ⊗ₜ[ℚ] (square A).rationalCycleClass 2 (Y j)) ∧
        ∃ (hY : ∀ j, (square A).rationalCycleClass 2 (Y j) ∈ squareMiddleHodgeClasses A)
          (β : Basis (Fin 2) ℚ (squareMiddleExceptionalQuotient A)),
          ∀ j, β j = (squareMiddleDivisorProducts A).mkQ ⟨(square A).rationalCycleClass 2 (Y j), hY j⟩ := by
  classical
  obtain ⟨D,hD,z',L,Z,hZ⟩ := exists_curve_transposes_of_supported_projected_words
    m B R C hC g hK hE τ n hdim d hd hQ hV f hSup
  exact exists_mumford_1969_cycles_basis_of_detecting_curves Z (productOfCurves_complexDimension C hC)
    hK hE τ realLabels hLabels b hb z hz hn a ha hga μ hμ A hnonCM e m hη active W hW
    hm horient hplus hminus B R C (curveFactorProjection C) g D hD hZ

#print axioms exists_mumford_1969_cycles_basis_of_resolved_supports

/-- Forward actions of algebraic curve correspondences suffice when their
projected range contains the sixteen marked words. The adjoint of the
projection must act as the identity on those words. -/
theorem exists_mumford_1969_cycles_basis_of_projected_curve_range
    (hK : finrank ℚ K = 2) (hE : finrank K E = 3) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (realLabels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hLabels : ∀ i x, realLabels i x = τ i (algebraMap F E x))
    (b : F) (hb : b ≠ 0) (z : K) (hz : z ≠ 0) (hn : Algebra.norm ℚ z = Algebra.norm ℚ b)
    (a : K) (ha : a ≠ 0) (hga : TraceForm.cmFieldConjugation K a = -a)
    (μ : F) (hμ : μ ∉ Set.range (algebraMap ℚ F))
    (A : AbelianVariety) (hnonCM : ¬ A.HasCMH1)
    (e : H1 A ≃ₗ[ℚ] fixedVectors (TraceForm.cmFieldConjugation K) (cmNormalizedQuaternionTensor τ b z))
    (m : MarkedPeriod E) (hη : m.η = -(algebraMap F E b * m.ξ)) (active : Fin 3) (W : SL(2, ℂ))
    (hW : weightOneAction (canonicalH1 A.variety) (Units.mk0 Complex.I Complex.I_ne_zero) =
      factorwiseAction (singleWordBasis
        (nativeCorestrictionWordBasis hK hE τ realLabels hLabels b hb z hz hn a ha hga A e))
        (oneFactorMatrix active W.val))
    (hm : m.active = labels τ active) (horient : ∀ i, m.orient (labels τ i) = true)
    (hplus : ∀ x ∈ m.holomorphicAt m.active, W.val.mulVec ![x.1,x.2] = Complex.I • ![x.1,x.2])
    (hminus : ∀ x ∈ m.antiholomorphicAt m.active, W.val.mulVec ![x.1,x.2] = -Complex.I • ![x.1,x.2])
    (B : CMKnownResults.CM.HodgeRealization (markedHodge m))
    (R : CMKnownResults.CM.HodgeRealization (ellipticType hK).hodgeStructure)
    (C : Fin 5 → Variety) (hC : ∀ i, (C i).complexDimension = 1)
    (g : ∀ i, (C i).toOver ⟶ (auxiliaryFactor B.abelianVariety R.abelianVariety i).toOver)
    (n : ℕ) (hdim : 5 + n = 2 * (auxiliaryProduct B.abelianVariety R.abelianVariety).variety.complexDimension)
    (d : Bool × Word → ℂ) (hd : ∀ i, d i ≠ 0)
    (hQ : ∀ (i j : Bool × Word),
      LinearMap.BilinForm.baseChange ℂ (pairingLinear (productOfCurves C) 5 5
        (by rw [productOfCurves_complexDimension C hC]))
        (pulledProjectedWord m B R C g τ (!i.1,i.2))
        (pulledProjectedWord m B R C g τ j) = if i = j then d i else 0)
    {I : Type} [Fintype I] {V : I → Variety} (Z : ∀ i, CurveCorrespondence (V i) (productOfCurves C))
    (P Q : Module.End ℚ ((productOfCurves C).rationalCohomology 5))
    (hAdj : ∀ x y, pairing (productOfCurves C) 5 5
      (by rw [productOfCurves_complexDimension C hC]) (P x) y =
        pairing (productOfCurves C) 5 5 (by rw [productOfCurves_complexDimension C hC]) x (Q y))
    (hFix : ∀ i : Bool × Word, Q.baseChange ℂ (pulledProjectedWord m B R C g τ i) =
      pulledProjectedWord m B R C g τ i)
    (hSup : ∀ i : Bool × Word, pulledProjectedWord m B R C g τ i ∈
      ((P.comp (sumForward Z)).baseChange ℂ).range) :
    ∃ (M : FiniteGaloisIntermediateField ℚ (algebraicClosure ℚ ℂ)) (k : M →ₐ[ℚ] ℂ)
      (embeddings : Fin 3 ≃ (F →ₐ[ℚ] M)) (v : Basis FactorWord M (M ⊗[ℚ] H1 A))
      (b₀ : Basis (Fin 8) ℚ (H1 A)),
      (∀ i, realLabels i = k.comp (embeddings i)) ∧
      (∀ w, Mumford.HodgeCircle.extendCoefficients k (H1 A) (v w) =
        nativeCorestrictionWordBasis hK hE τ realLabels hLabels b hb z hz hn a ha hga A e w) ∧
      ∃ Y : Fin 2 → RationalDimensionCycle (square A) 2,
        (∀ j, ∑ i, embeddings i (if j = 0 then μ else μ ^ 2) •
          ((2 * squarePolarizationScalar M A (cup A) b₀ v (fubiniStudyClassQ A.variety)) ^ 2 •
            squareOperatorComparison M A (cup A) b₀ v
              (Mumford.Contractions.extendCoefficients (exceptionalProjector i))) =
          (1 : M) ⊗ₜ[ℚ] (square A).rationalCycleClass 2 (Y j)) ∧
        ∃ (hY : ∀ j, (square A).rationalCycleClass 2 (Y j) ∈ squareMiddleHodgeClasses A)
          (β : Basis (Fin 2) ℚ (squareMiddleExceptionalQuotient A)),
          ∀ j, β j = (squareMiddleDivisorProducts A).mkQ ⟨(square A).rationalCycleClass 2 (Y j), hY j⟩ := by
  classical
  obtain ⟨D,hD,hDetect⟩ := exists_curve_transpose_detection_of_projectedWord_range_afterProjection
    m B R C hC g hK hE τ n hdim d hd hQ Z P Q hAdj hFix hSup
  exact exists_mumford_1969_cycles_basis_of_detecting_curves Z (productOfCurves_complexDimension C hC)
    hK hE τ realLabels hLabels b hb z hz hn a ha hga μ hμ A hnonCM e m hη active W hW
    hm horient hplus hminus B R C (curveFactorProjection C) g D hD hDetect

#print axioms exists_mumford_1969_cycles_basis_of_projected_curve_range

end
end Mumford.MumfordSquare
