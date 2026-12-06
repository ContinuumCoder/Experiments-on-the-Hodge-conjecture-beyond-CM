import MumfordUpstream.FiniteSplitWordBasis
import MumfordUpstream.QuaternionWeightOneGalois

/-! The complex word basis of the rational quaternion model is the scalar
extension of a basis over a finite subfield of the complex numbers. -/

namespace Mumford.HodgeCircle

open Module TensorProduct Mumford.PowerTensorCoordinates Mumford.QuaternionTriple
open Mumford.QuaternionTensor Mumford.QuaternionMatrixDescent Mumford.QuaternionSector
open Mumford.QuadraticSemilinearDescent
open Mumford.AbelianPowerHodge Mumford.Contractions
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM ScalarDescent.CM
open scoped TensorProduct

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {K E U : Type*} [Field K] [Field E] [AddCommGroup U] [Module ℚ U]
  [Algebra ℚ K] [Algebra ℚ E] [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ]
  [FiniteDimensional ℚ K] [FiniteDimensional K E] [Algebra.IsSeparable K E]

omit [Algebra.IsSeparable K E] in
private theorem sector_entry_integral (τ : Fin 3 → E →ₐ[K] ℂ) (w : TensorModule K E) (i : FactorWord) :
    IsIntegral ℚ (sectorCoordinates τ w i) := by
  let : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ K E
  have hK (v : K) : IsIntegral ℚ (algebraMap K ℂ v) :=
    (Algebra.IsIntegral.isIntegral v).map (IsScalarTower.toAlgHom ℚ K ℂ)
  have hE (l : Fin 3) (v : E) : IsIntegral ℚ (τ l v) :=
    (Algebra.IsIntegral.isIntegral v).map ((τ l).restrictScalars ℚ)
  obtain ⟨j,rfl⟩ := wordEquiv.surjective i
  change IsIntegral ℚ (sectorCoordinates τ w (words j))
  rw [sectorCoordinates_words]
  fin_cases j
  · exact hK w.1
  · exact hE 0 w.2.1
  · exact hE 1 w.2.1
  · exact hE 2 w.2.1
  · exact hE 2 w.2.2.1
  · exact hE 1 w.2.2.1
  · exact hE 0 w.2.2.1
  · exact hK w.2.2.2

/-- The concrete rational quaternion word model already supplies the
finite splitting basis needed in the finite trace. All coefficients used
to generate the field are values of algebraic field embeddings. -/
theorem exists_finite_quaternion_word_basis
    (g : K ≃ₐ[ℚ] K) (J : TensorModule K E →ₛₗ[g.toRingHom] TensorModule K E)
    (hJ : Function.Involutive J) (hK : finrank ℚ K = 2) (a : K) (ha : a ≠ 0) (hga : g a = -a)
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (hE : finrank K E = 3)
    (e : U ≃ₗ[ℚ] fixedVectors g J) (b₀ : Basis FactorWord ℚ U) :
    let d := Basis.ofEquivFun ((e.baseChange ℚ ℂ _ _).trans (rationalWordEquiv g J hJ hK a ha hga τ hE))
    ∃ (L : IntermediateField ℚ ℂ), FiniteDimensional ℚ L ∧
      ∃ b : Basis FactorWord L (L ⊗[ℚ] U), ∀ j, extendCoefficients L.val U (b j) = d j := by
  dsimp only
  apply exists_finite_split_basis_of_integral_entries b₀
  intro i j
  simp only [Basis.equivFun_ofEquivFun, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    rationalWordEquiv_tmul, one_smul]
  exact sector_entry_integral τ (e (b₀ j)).val i

#print axioms exists_finite_quaternion_word_basis

/-- A single rational comparison with the quaternion fixed form gives
both pieces of the coefficient data for the cycle theorem, in the same
split basis. The norm and label comparisons are those of the original
quaternion module. -/
theorem exists_finite_and_semilinear_quaternion_basis
    {F : Type*} [Field F] [Algebra ℚ F] [Algebra F E]
    (g : K ≃ₐ[ℚ] K) (J : TensorModule K E →ₛₗ[g.toRingHom] TensorModule K E)
    (hJ : Function.Involutive J) (hK : finrank ℚ K = 2) (a : K) (ha : a ≠ 0) (hga : g a = -a)
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (hE : finrank K E = 3)
    (e : U ≃ₗ[ℚ] fixedVectors g J) (b₀ : Basis FactorWord ℚ U)
    (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hLabels : ∀ i x, labels i x = τ i (algebraMap F E x))
    (t : ℂ ≃ₐ[ℚ] ℂ) (hg : g ≠ 1)
    (ht : ∀ x : K, t (algebraMap K ℂ x) = algebraMap K ℂ (g x))
    (htFix : ∀ i (x : F), t (labels i x) = labels i x)
    (B : Fin 3 → ℂ) (hB : ∀ j, B j ≠ 0) (n : ℂ) (hn : n ≠ 0)
    (hNorm : ∀ (w : TensorModule K E), quadraticOperator t.toRingEquiv B (sectorCoordinates τ w) =
      n • sectorCoordinates τ (J w)) :
    let d := Basis.ofEquivFun ((e.baseChange ℚ ℂ _ _).trans (rationalWordEquiv g J hJ hK a ha hga τ hE))
    ∃ (L : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ L) (b : Basis FactorWord L (L ⊗[ℚ] U)),
      (∀ j, extendCoefficients L.val U (b j) = d j) ∧
      ∃ φ : (ℂ ≃ₐ[ℚ] ℂ) → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ ≃+* Matrix (Fin 2) (Fin 2) ℂ,
        (∀ σ j (z : ℂ), φ σ j (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z) =
          algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (σ z)) ∧
        ∀ σ i (M : Matrix (Fin 2) (Fin 2) ℂ) v,
          scalarConjugate ℚ ℂ U σ (factorwiseAction (singleWordBasis d) (oneFactorMatrix i M) v) =
            factorwiseAction (singleWordBasis d) (oneFactorMatrix (embeddingPermutation labels σ i)
              (φ σ (embeddingPermutation labels σ i) M)) (scalarConjugate ℚ ℂ U σ v) := by
  dsimp only
  obtain ⟨L,hL,b,hCoeff⟩ := exists_finite_quaternion_word_basis g J hJ hK a ha hga τ hE e b₀
  refine ⟨L,hL,b,hCoeff,?_⟩
  apply factor_transports_of_quaternion_word_action
  exact exists_quaternion_word_coefficient_action g J hJ hK a ha hga τ hE e labels hLabels t hg ht htFix B hB n hn hNorm

#print axioms exists_finite_and_semilinear_quaternion_basis

end

end Mumford.HodgeCircle
