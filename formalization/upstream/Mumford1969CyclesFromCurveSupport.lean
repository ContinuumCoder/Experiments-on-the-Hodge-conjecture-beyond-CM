import MumfordUpstream.Mumford1969CanonicalSupport
import MumfordUpstream.Mumford1969ClassicalSquare

/-! # The two exceptional cycles of Example 4.1 from the support curves -/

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
set_option maxHeartbeats 3200000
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
private abbrev ellipticHodge (hK : finrank ℚ K = 2) :=
  (Mumford.QuadraticCompanion.chosenType hK σK).hodgeStructure

/-- Support curves detecting the projected normalized cube give the two
specified weighted cycle classes in Example 4.1, and their classes are a
basis in the actual quotient by products of divisors. -/
theorem exists_mumford_1969_cycles_basis_of_detecting_curves
    {I : Type} [Fintype I] [DecidableEq I] {C : I → Variety} {X : Variety}
    (Z : ∀ i, CurveCorrespondence (C i) X) (hX : X.complexDimension = 5)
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
    (R : CMKnownResults.CM.HodgeRealization (ellipticHodge hK))
    (L : Fin 5 → Variety) (pr : ∀ i, X.toOver ⟶ (L i).toOver)
    (g : ∀ i, (L i).toOver ⟶ (auxiliaryFactor B.abelianVariety R.abelianVariety i).toOver)
    (D : Module.End ℚ ((auxiliaryProduct B.abelianVariety R.abelianVariety).variety.rationalCohomology 5))
    (hSpan : ((nativeWordImage 4 (auxiliaryFactor B.abelianVariety R.abelianVariety) D).subtype.baseChange ℂ).range =
      Submodule.span ℂ (Set.range fun ow : Bool × Word => projectedOrientedWord B R τ ow.1 ow.2))
    (hSupport : Function.Injective ((sumTranspose Z).comp
      ((pullback (auxiliaryComparison L pr B.abelianVariety R.abelianVariety g) 5).comp
        (nativeWordImage 4 (auxiliaryFactor B.abelianVariety R.abelianVariety) D).subtype))) :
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
  have hKernel := exists_positiveMarkedKernel_of_detecting_curves Z hX
    hK hE τ realLabels hLabels b hb z hz hn a ha hga A e m active W.val hW
    hm horient hplus hminus B R L pr g D hSpan hSupport
  exact exists_cubic_weight_cycles_basis_of_positive_marked_kernel
    hK hE τ realLabels hLabels b hb z hz hn a ha hga μ hμ A hnonCM e active W hW m hη hKernel

#print axioms exists_mumford_1969_cycles_basis_of_detecting_curves

end

end Mumford.MumfordSquare
