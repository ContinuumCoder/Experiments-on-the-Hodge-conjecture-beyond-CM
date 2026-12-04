import MumfordUpstream.MumfordCMBranch
import MumfordUpstream.MumfordPowerHodge
import MumfordUpstream.CubicFactorSemilinearity
import MumfordUpstream.QuaternionCMConjugation
import MumfordUpstream.WeightOneEigenlines
import OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs
import OAI.AlgebraicGeometry.ComplexMultiplication.FieldProductComponents
import OAI.AlgebraicGeometry.ComplexMultiplication.CoordinateSum

/-! The split Hodge group of the original non-CM fourfold from its
rational quaternion period. -/

namespace Mumford.AbelianPowerHodge

open Module OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM ScalarDescent.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.HodgeCircle Mumford.PowerTensorCoordinates Mumford.QuaternionTriple
open Mumford.QuaternionTensor Mumford.QuaternionMatrixDescent Mumford.QuaternionSector
open Mumford.QuadraticSemilinearDescent Mumford.CMHodgeProduct
open Mumford.Contractions (embeddingPermutation)
open scoped MatrixGroups TensorProduct

noncomputable section

set_option maxHeartbeats 3900000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

private abbrev H1 (A : AbelianVariety) := A.variety.rationalCohomology 1
private abbrev Word := PowerTensorCoordinates.FactorWord
private abbrev GalC := ℂ ≃ₐ[ℚ] ℂ
private abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ
private abbrev SL₂ := SL(2, ℂ)

/-- The original abelian variety is CM if its actual Hodge structure
has the field-product model given by the commutative cubic branch. -/
private theorem hasCMH1_of_canonicalFieldProduct (A : AbelianVariety)
    (M : HodgeProduct (canonicalH1 A.variety)) : A.HasCMH1 :=
  ⟨canonicalH1 A.variety, rfl, rfl, ⟨{
    numberOfComponents := M.n
    component := FieldProductComponents.cmProductComponent M.K M.comparison _ M.hodge
    isInternal := CoordinateSum.cmCoordinateSubspaces_internal M.K M.comparison }⟩⟩

/-- Non-CM for the actual abelian variety, together with the active Weil
operator and the arithmetic word transport, supplies all independent
standard factors on its original first Betti cohomology. -/
theorem splitStandard_mem_of_native_nonCM_period
    {F : Type*} {ι : Type} [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F]
    [Fintype ι] [LinearOrder ι] (A : AbelianVariety) (hnonCM : ¬ A.HasCMH1)
    (b₀ : Basis ι ℚ (H1 A)) (d : Basis Word ℂ (Complexification (H1 A)))
    (active : Fin 3) (W : SL₂)
    (hWeil : weightOneAction (canonicalH1 A.variety) (Units.mk0 Complex.I Complex.I_ne_zero) =
      factorwiseAction (singleWordBasis d) (oneFactorMatrix active W.val))
    (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hReal : ∀ x, (labels active x).im = 0)
    (hWord : ∀ σ : GalC, ∃ (G : Fin 3 → M₂ˣ) (c : ℂ), c ≠ 0 ∧
      ∀ v, d.equivFun (scalarConjugate ℚ ℂ (H1 A) σ v) =
        c • coordinateCoefficientTransport σ.toRingEquiv (embeddingPermutation labels σ) G (d.equivFun v))
    (g : Fin 3 → SL₂) :
    tensorStandardRepresentation (singleWordBasis d) g ∈
      rationalAlgebraicHodgeGroup (canonicalH1 A.variety) b₀ := by
  let H := canonicalH1 A.variety
  obtain ⟨q, hTyped⟩ := exists_typed_gauge_of_active_SL2_weil_operator H d active W hWeil
  let T := tensorStandardRepresentation (singleWordBasis d) q
  let t := d.map T
  have hTypes (w : Word) : t w ∈ H.signSubspace (decide (w active = 0)) := hTyped w
  obtain ⟨φ, hScalar, hFactors⟩ :=
    factor_transports_of_quaternion_word_action d (embeddingPermutation labels) hWord
  choose P c _ hWords using fun σ => exists_word_comparison_of_factor_transport d σ
    (embeddingPermutation labels σ) (φ σ) (hScalar σ)
    (factorwise_transport_of_individual_factors d σ (embeddingPermutation labels σ) (φ σ) (hFactors σ))
  let R (σ : GalC) := q⁻¹ * transportSplitTensor σ (embeddingPermutation labels σ) (P σ) q * P σ
  have hWords' (σ : GalC) (w : Word) : scalarConjugate ℚ ℂ (H1 A) σ (t w) =
      c σ • factorwiseAction (singleWordBasis t) (fun l => (R σ l).val)
        (t (w ∘ (embeddingPermutation labels σ).symm)) :=
    word_comparison_after_standard_gauge d σ (embeddingPermutation labels σ) (P σ) q (c σ) (hWords σ) w
  obtain hCM | hSplit := cubicHodgeGroup_CM_or_contains_split_factors H b₀
    (canonicalH1Polarization A.variety) t active hTypes labels hReal R c hWords'
  · obtain ⟨M⟩ := hCM
    exact False.elim (hnonCM (hasCMH1_of_canonicalFieldProduct A M))
  · have ht : singleWordBasis t = (singleWordBasis d).map T := by
      ext i
      simp [t, T]
    have he := hSplit (q⁻¹ * g * q)
    rw [ht, gauge_tensor_basis] at he
    exact he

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
local notation "hQ" => And.left (cmNormalizedQuaternionTensor_comparison hK τ labels hLabels b hb z hz hn)

/-- The ordered split basis attached to a rational identification with the
normalized corestriction standard at the original period. -/
def nativeCorestrictionWordBasis (A : AbelianVariety) (e : H1 A ≃ₗ[ℚ] fixedVectors γ Q) :
    Basis Word ℂ (Complexification (H1 A)) :=
  Basis.ofEquivFun ((e.baseChange ℚ ℂ _ _).trans (rationalWordEquiv γ Q hQ hK a ha hga τ hE))

/-- The original polarized, non-CM quaternion period has the actual
coefficient-extended split action required in the square argument. -/
theorem split_factorAction_of_native_corestriction
    {L : Type*} {ι : Type} [Field L] [Algebra ℚ L] [Fintype ι] [LinearOrder ι]
    (k : L →ₐ[ℚ] ℂ) (A : AbelianVariety) (hnonCM : ¬ A.HasCMH1)
    (e : H1 A ≃ₗ[ℚ] fixedVectors γ Q)
    (b₀ : Basis ι ℚ (H1 A)) (v : Basis Word L (L ⊗[ℚ] H1 A))
    (hv : ∀ w, extendCoefficients k (H1 A) (v w) =
      nativeCorestrictionWordBasis hK hE τ labels hLabels b hb z hz hn a ha hga A e w)
    (active : Fin 3) (W : SL₂)
    (hWeil : weightOneAction (canonicalH1 A.variety) (Units.mk0 Complex.I Complex.I_ne_zero) =
      factorwiseAction (singleWordBasis
        (nativeCorestrictionWordBasis hK hE τ labels hLabels b hb z hz hn a ha hga A e))
        (oneFactorMatrix active W.val))
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) L) (hM : ∀ l, (M l).det = 1) :
    ∃ S : Complexification (H1 A) ≃ₗ[ℂ] Complexification (H1 A),
      (∀ x, extendCoefficients k _ (Mumford.ExteriorSquare.factorAction v M x) =
        S (extendCoefficients k _ x)) ∧
      S ∈ rationalAlgebraicHodgeGroup (canonicalH1 A.variety) b₀ := by
  let d := nativeCorestrictionWordBasis hK hE τ labels hLabels b hb z hz hn a ha hga A e
  let g (i : Fin 3) : SL₂ := ⟨k.toRingHom.mapMatrix (M i), by
    rw [← RingHom.map_det, hM i, map_one]⟩
  refine ⟨tensorStandardRepresentation (singleWordBasis d) g,
    extend_factorAction k A v d hv M g (fun _ => rfl), ?_⟩
  apply splitStandard_mem_of_native_nonCM_period A hnonCM b₀ d active W hWeil labels
  · intro x
    have h := NumberField.IsTotallyReal.complexEmbedding_isReal (labels active).toRingHom
    have he := RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp h) x
    have hi := congrArg Complex.im he
    change -(labels active x).im = (labels active x).im at hi
    linarith
  · exact cmNormalizedQuaternionTensor_word_action hK hE τ labels hLabels b hb z hz hn a ha hga e

#print axioms splitStandard_mem_of_native_nonCM_period
#print axioms split_factorAction_of_native_corestriction

end

end Mumford.AbelianPowerHodge
