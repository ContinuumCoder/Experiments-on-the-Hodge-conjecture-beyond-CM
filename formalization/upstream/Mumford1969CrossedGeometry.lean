import MumfordUpstream.MumfordSquareNativeBasis
import MumfordUpstream.MumfordNativeQuaternionGauge
import MumfordUpstream.MarkedAuxiliaryOppositeSector
import MumfordUpstream.FourSlotNormalizedCycleClasses
import MumfordUpstream.FourSlotCycleExtension

/-! # The two exceptional cycles from the positive normalized cube -/

namespace Mumford.MumfordSquare

open Module OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.ScalarDescent.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open WeightOne.CM EmbeddingHodgeType.CM
open Mumford.AbelianProducts Mumford.AbelianPowerHodge Mumford.AllPowersPairings
open Mumford.Contractions Mumford.ExteriorTensor Mumford.GeometricCorrespondences
open Mumford.HodgeCircle (oneFactorMatrix weightOneAction)
open Mumford.PowerTensorCoordinates (FactorWord factorwiseAction)
open Mumford.QuaternionHodgeStructure Mumford.QuaternionMatrixDescent Mumford.QuaternionTriple
open Mumford.QuadraticSemilinearDescent
open Mumford.ExteriorSquare (geometricCupComparison)
open scoped MatrixGroups TensorProduct

noncomputable section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

private abbrev H1 (A : AbelianVariety) := A.variety.rationalCohomology 1
private abbrev cup (A : AbelianVariety) := geometricCupComparison A (canonicalH1 A.variety) rfl rfl
private abbrev conj : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ

variable {F K E : Type} [Field F] [NumberField F] [Algebra ℚ F] [NumberField.IsTotallyReal F]
  [Field K] [NumberField K] [Algebra ℚ K] [NumberField.IsCMField K]
  [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Algebra F E] [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ F E]
  [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ] [FiniteDimensional K E] [Algebra.IsSeparable K E]

/-- A rational correspondence realizes the positively oriented ordered
words of the normalized cube in the given actual first Betti group. -/
def HasPositiveMarkedKernel (A : AbelianVariety) (hA : A.variety.complexDimension = 4)
    (m : MarkedPeriod E) (hK : finrank ℚ K = 2) (σ : K →ₐ[ℚ] ℂ)
    (l : Fin 3 → Emb E) (d : Basis FactorWord ℂ (extendedH1 ℂ A)) : Prop :=
    let H := hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem
    let ε := Mumford.QuadraticCompanion.chosenType hK σ
    ∃ (B : CMKnownResults.CM.HodgeRealization H) (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure),
      ∃ T : Correspondence (auxiliaryProduct B.abelianVariety R.abelianVariety).variety A.variety 3 1,
        ∃ (s : ℂ), s ≠ 0 ∧ ∀ w : FactorWord, ((T.realizedDegreeFive hA).baseChange ℂ)
          (nativeH1ProductClass ℂ 4 (auxiliaryFactor B.abelianVariety R.abelianVariety) (fun j =>
            markedAuxiliarySlotFamily H B l ε R σ j (Fin.append w (fun _ : Fin 2 => 0) j))) = s • d w

variable (hK : finrank ℚ K = 2) (hE : finrank K E = 3) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
  (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hLabels : ∀ i x, labels i x = τ i (algebraMap F E x))
  (b : F) (hb : b ≠ 0) (z : K) (hz : z ≠ 0) (hn : Algebra.norm ℚ z = Algebra.norm ℚ b)
  (a : K) (ha : a ≠ 0) (hga : TraceForm.cmFieldConjugation K a = -a)

local notation "γ" => TraceForm.cmFieldConjugation K
local notation "Q" => cmNormalizedQuaternionTensor τ b z

/-- The positive marked kernel of the normalized exterior cube supplies
the actual two weighted rational exceptional cycles. The negative-sector
kernel action and all eight normalized crossed memberships follow from
conjugation and the labelled polarization divisors. -/
theorem cubic_weight_cycles_basis_of_positive_marked_kernel
    {L : Type*} {ι : Type} [Field L] [Algebra ℚ L] [CharZero L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
    [Fintype ι] [LinearOrder ι] [LinearOrder (Fin 2 × ι)]
    (k : L →ₐ[ℚ] ℂ) (hF : finrank ℚ F = 3) (embeddings : Fin 3 ≃ (F →ₐ[ℚ] L))
    (hEmbeddings : ∀ i, labels i = k.comp (embeddings i))
    (μ : F) (hμ : μ ∉ Set.range (algebraMap ℚ F))
    (A : AbelianVariety) (hA : A.variety.complexDimension = 4) (hnonCM : ¬ A.HasCMH1)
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
    (m : MarkedPeriod E) (hη : m.η = -(algebraMap F E b * m.ξ))
    (hKernel : HasPositiveMarkedKernel A hA m hK (IsScalarTower.toAlgHom ℚ K ℂ)
      (fun l => (τ l).restrictScalars ℚ)
      (nativeCorestrictionWordBasis hK hE τ labels hLabels b hb z hz hn a ha hga A e)) :
    ∃ Z : Fin 2 → RationalDimensionCycle (square A) 2,
      (∀ j, ∑ i, embeddings i (if j = 0 then μ else μ ^ 2) •
        ((2 * squarePolarizationScalar L A (cup A) b₀ v p) ^ 2 •
          squareOperatorComparison L A (cup A) b₀ v
            (Mumford.Contractions.extendCoefficients (exceptionalProjector i))) =
        (1 : L) ⊗ₜ[ℚ] (square A).rationalCycleClass 2 (Z j)) ∧
      ∃ (hZ : ∀ j, (square A).rationalCycleClass 2 (Z j) ∈ squareMiddleHodgeClasses A)
        (B : Basis (Fin 2) ℚ (squareMiddleExceptionalQuotient A)),
        ∀ j, B j = (squareMiddleDivisorProducts A).mkQ ⟨(square A).rationalCycleClass 2 (Z j), hZ j⟩ := by
  let H := hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem
  let σ := IsScalarTower.toAlgHom ℚ K ℂ
  let ε := Mumford.QuadraticCompanion.chosenType hK σ
  let β := algebraMap F E b
  let ℓs : Fin 3 → Emb E := fun j => (τ j).restrictScalars ℚ
  let d := nativeCorestrictionWordBasis hK hE τ labels hLabels b hb z hz hn a ha hga A e
  have hξ : m.ξ ≠ 0 := by
    intro h
    simpa [h] using m.opposite_signs
  have hβ : β ≠ 0 := (map_ne_zero (algebraMap F E)).mpr hb
  have hπ : m.auxiliaryTracePolarization.form = traceBinary E m.ξ (-(β * m.ξ)) :=
    m.auxiliaryTracePolarization_form.trans (by rw [hη])
  unfold HasPositiveMarkedKernel at hKernel
  obtain ⟨B,R,T,s,hs,hT⟩ := hKernel
  obtain ⟨hc,hr,hD⟩ := marked_auxiliary_divisor_family m.holomorphicAt m.antiholomorphicAt
    m.complementary m.conjugate_mem B m.auxiliaryTracePolarization β m.ξ hβ hξ hπ
    (Module.finBasis ℚ E) (Module.finBasis ℚ K) ℓs ε R σ
  let x := markedAuxiliarySlotFamily H B ℓs ε R σ
  let y := markedNegativeAuxiliarySlotFamily H B ℓs β ε R σ
  let c (j : Fin 3) := ((conjugateEmbedding (ℓs j)) m.ξ)⁻¹
  let r (_ : Fin 2) := ((conjugateEmbedding σ) ε.imaginaryElement)⁻¹
  let n := algebraMap K ℂ z
  let t := conj s * n⁻¹
  have ht : t ≠ 0 := mul_ne_zero ((map_ne_zero conj).mpr hs) (inv_ne_zero ((map_ne_zero (algebraMap K ℂ)).mpr hz))
  have hre (j : Fin 3) : (conjugateEmbedding (ℓs j)) β = (ℓs j) β := by
    change conj (τ j (algebraMap F E b)) = τ j (algebraMap F E b)
    have h := NumberField.IsTotallyReal.complexEmbedding_isReal (labels j).toRingHom
    have hh : conj (labels j b) = labels j b :=
      RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp h) b
    exact (congrArg conj (hLabels j b)).symm.trans (hh.trans (hLabels j b))
  let f := auxiliaryFactor B.abelianVariety R.abelianVariety
  have hOpp (w : FactorWord) : ((T.realizedDegreeFive hA).baseChange ℂ)
      (nativeH1ProductClass ℂ 4 f (fun j => y j (Fin.append w (fun _ : Fin 2 => 0) j))) = t • d w :=
    markedAuxiliary_opposite_map H B ℓs β hre ε R σ d n s
      (fun j => (map_ne_zero (τ j)).mpr hβ)
      (nativeCorestrictionWordBasis_conjugation hK hE τ labels hLabels b hb z hz hn a ha hga A e)
      (T.realizedDegreeFive hA) hT w
  have hCross := crossed_classes_of_normalized_auxiliary A B.abelianVariety R.abelianVariety hA T T
    (cup (halfProduct B.abelianVariety R.abelianVariety 1)) ℂ (cup A) b₀ d x y c r s t hs ht hc hr hT hOpp hD
  refine cubic_weight_cycles_basis_of_native_corestriction hK hE τ labels hLabels b hb z hz hn a ha hga
    k hF embeddings hEmbeddings μ hμ A hnonCM e b₀ v hv active W hWeil p hp hp₀ ?_
  intro q
  exact crossed_class_of_complex_crossed_class k A (cup A) b₀ v d hv q (by simpa only [one_smul] using hCross q 1) _

#print axioms cubic_weight_cycles_basis_of_positive_marked_kernel

end

end Mumford.MumfordSquare
