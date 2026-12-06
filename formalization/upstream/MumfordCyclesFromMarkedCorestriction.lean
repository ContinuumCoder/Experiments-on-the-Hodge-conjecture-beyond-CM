import MumfordUpstream.MumfordCyclesFromQuaternionModel
import MumfordUpstream.QuaternionCMConjugation
import MumfordUpstream.QuaternionOriginalStandard

/-! The split corestriction marking determines the rational Betti comparison
used by the cycle theorem. The Weil operator is compared before the marking
is transported to this Betti basis. -/

namespace Mumford.AbelianPowerHodge

open Module OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM ScalarDescent.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open Mumford.HodgeCircle Mumford.PowerTensorCoordinates Mumford.Contractions
open Mumford.ExteriorSquare (HodgeOne CupComparison)
open Mumford.AllPowersPairings (powerVariety)
open Mumford.GeometricCorrespondences Mumford.PairingCycleConstruction
open Mumford.QuaternionTensor Mumford.QuaternionMatrixDescent Mumford.QuaternionSector
open Mumford.QuadraticSemilinearDescent
open scoped MatrixGroups TensorProduct

noncomputable section

set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000

private abbrev H1 (A : AbelianVariety) := A.variety.rationalCohomology 1

variable {F K E : Type*} [Field F] [NumberField F] [Algebra ℚ F] [NumberField.IsTotallyReal F]
  [Field K] [NumberField K] [Algebra ℚ K] [NumberField.IsCMField K]
  [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Algebra F E] [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ F E]
  [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ] [FiniteDimensional K E] [Algebra.IsSeparable K E]

variable (hK : finrank ℚ K = 2) (hE : finrank K E = 3) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
  (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hLabels : ∀ i x, labels i x = τ i (algebraMap F E x))
  (b : F) (hb : b ≠ 0) (z : K) (hz : z ≠ 0) (hn : Algebra.norm ℚ z = Algebra.norm ℚ b)
  (a : K) (ha : a ≠ 0) (hga : TraceForm.cmFieldConjugation K a = -a)

local notation "g" => TraceForm.cmFieldConjugation K
local notation "T" => cmNormalizedQuaternionTensor τ b z
local notation "hT" => And.left (cmNormalizedQuaternionTensor_comparison hK τ labels hLabels b hb z hz hn)

omit [Algebra.IsSeparable K E] in
/-- The rational equivalence attached to the corestriction action of the
original fourfold. -/
def markedCorestrictionEquiv (A : AbelianVariety) (hA : A.variety.complexDimension = 4)
    (ρ : commutingEnd g T →+* End ℚ (H1 A)) : H1 A ≃ₗ[ℚ] fixedVectors g T :=
  Classical.choose (exists_original_period_comparison A hA g T hT hK hE a ha hga ρ)

omit [Algebra.IsSeparable K E] in
private theorem markedCorestrictionEquiv_intertwines (A : AbelianVariety) (hA : A.variety.complexDimension = 4)
    (ρ : commutingEnd g T →+* End ℚ (H1 A)) :
    let e := markedCorestrictionEquiv hK hE τ labels hLabels b hb z hz hn a ha hga A hA ρ
    ∀ (m : commutingEnd g T) v, e (ρ m v) = restrictEnd g T m (e v) :=
  Classical.choose_spec (exists_original_period_comparison A hA g T hT hK hE a ha hga ρ)

/-- The split word basis on the quaternion fixed form before comparison
with the Betti cohomology of the fourfold. -/
def corestrictionWordBasis : Basis FactorWord ℂ (Complexification (fixedVectors g T)) :=
  Basis.ofEquivFun (rationalWordEquiv g T hT hK a ha hga τ hE)

/-- The same basis on the actual Betti cohomology under the marked action. -/
def markedCorestrictionWordBasis (A : AbelianVariety) (hA : A.variety.complexDimension = 4)
    (ρ : commutingEnd g T →+* End ℚ (H1 A)) : Basis FactorWord ℂ (Complexification (H1 A)) :=
  quaternionPeriodBasis A g T hT hK a ha hga τ hE
    (markedCorestrictionEquiv hK hE τ labels hLabels b hb z hz hn a ha hga A hA ρ)

/-- The self-power result for a marked original fourfold. The marking
records the Weil operator as a complex combination of rational algebra
operators. The comparison of the algebraic pairing kernels with the
target Betti tensors remains an input. -/
theorem cycles_on_power_of_marked_corestriction
    {ι κ : Type} [Fintype ι] [Fintype κ] [LinearOrder ι]
    (A B E₀ : AbelianVariety) (r : ℕ) [LinearOrder (Fin (r + 1) × ι)]
    (H : HodgeOne A) (J : HodgeOne (abelianPower A r)) (C : CupComparison (abelianPower A r) J)
    (h₁ : H.holomorphic = A.h1Holomorphic) (h₂ : H.antiholomorphic = A.h1Antiholomorphic)
    (j₁ : J.holomorphic = (abelianPower A r).h1Holomorphic) (j₂ : J.antiholomorphic = (abelianPower A r).h1Antiholomorphic)
    (P₀ : CM.Polarization.WeightOnePolarization H) (b₀ : Basis ι ℚ (H1 A))
    (hA : A.variety.complexDimension = 4) (ρ : commutingEnd g T →+* End ℚ (H1 A))
    (c : κ → ℂ) (m : κ → commutingEnd g T) (active : Fin 3) (W : SL(2, ℂ))
    (hMark : ∀ v, weightOneAction H (Units.mk0 Complex.I Complex.I_ne_zero) v =
      ∑ j, c j • (ρ (m j)).baseChange ℂ v)
    (hActive : ∀ v, ∑ j, c j • (restrictEnd g T (m j)).baseChange ℂ v =
      factorwiseAction (singleWordBasis (corestrictionWordBasis hK hE τ labels hLabels b hb z hz hn a ha hga))
        (oneFactorMatrix active W.val) v)
    (geometric : CubicPairingComparison A B E₀ r C b₀
      (markedCorestrictionWordBasis hK hE τ labels hLabels b hb z hz hn a ha hga A hA ρ))
    (p : ℕ) (x : (powerVariety A r).rationalCohomology (p+p))
    (hx : (powerVariety A r).IsRationalHodgeClass p x) :
    ∃ y : RationalDimensionCycle (powerVariety A r) p, (powerVariety A r).rationalCycleClass p y = x := by
  let e := markedCorestrictionEquiv hK hE τ labels hLabels b hb z hz hn a ha hga A hA ρ
  let L := e.baseChange ℚ ℂ _ _
  let d := markedCorestrictionWordBasis hK hE τ labels hLabels b hb z hz hn a ha hga A hA ρ
  let d₀ := corestrictionWordBasis hK hE τ labels hLabels b hb z hz hn a ha hga
  have he := markedCorestrictionEquiv_intertwines hK hE τ labels hLabels b hb z hz hn a ha hga A hA ρ
  have hrepr (v : Complexification (H1 A)) (i : PUnit.{1} × FactorWord) :
      (singleWordBasis d).repr v i = (singleWordBasis d₀).repr (L v) i := by
    simp only [singleWordBasis, Basis.repr_reindex_apply, Equiv.symm_symm, Equiv.punitProd_apply]
    change d.equivFun v i.2 = d₀.equivFun (L v) i.2
    simp only [d, d₀, markedCorestrictionWordBasis, quaternionPeriodBasis, corestrictionWordBasis,
      Basis.equivFun_ofEquivFun, LinearEquiv.trans_apply, L, e]
  have hWeil : weightOneAction H (Units.mk0 Complex.I Complex.I_ne_zero) =
      factorwiseAction (singleWordBasis d) (oneFactorMatrix active W.val) := by
    apply LinearMap.ext
    intro v
    apply (singleWordBasis d).repr.injective
    ext ⟨i,w⟩
    rw [hrepr (weightOneAction H (Units.mk0 Complex.I Complex.I_ne_zero) v), hMark,
      original_period_comparison_complexAction A g T ρ e he c m v, hActive]
    rw [factorwiseAction_repr, factorwiseAction_repr]
    simp only [hrepr]
    rfl
  have hCoeff := cmNormalizedQuaternionTensor_word_action hK hE τ labels hLabels b hb z hz hn a ha hga e
  obtain ⟨φ, hScalar, hFactors⟩ := factor_transports_of_quaternion_word_action d (embeddingPermutation labels) hCoeff
  obtain ⟨q, hTypes⟩ := exists_typed_gauge_of_active_SL2_weil_operator H d active W hWeil
  have hReal (x : F) : (labels active x).im = 0 := by
    have h := RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp
      (NumberField.IsTotallyReal.complexEmbedding_isReal (labels active).toRingHom)) x
    have him := congrArg Complex.im h
    change -(labels active x).im = (labels active x).im at him
    linarith
  let L₀ := geometric.coefficients
  let : FiniteDimensional ℚ L₀ := geometric.finiteCoefficients
  exact cycles_on_power_of_cubic_factor_transport L₀.val A B E₀ r H J C h₁ h₂ j₁ j₂ P₀ b₀ geometric.basis d
    geometric.basisComparison q active hTypes labels hReal φ hScalar hFactors
    geometric.divisors geometric.correspondence geometric.cycle geometric.bettiAction p x hx

#print axioms markedCorestrictionEquiv
#print axioms cycles_on_power_of_marked_corestriction

end

end Mumford.AbelianPowerHodge
