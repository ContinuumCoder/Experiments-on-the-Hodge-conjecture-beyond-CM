import Mumford.QuaternionRationalWordBasis
import MumfordUpstream.QuaternionCohomologyCoordinates

/-! Transport of the split quaternion coefficient action to rational first
cohomology, once identified with the rational module of the original datum. -/

namespace Mumford.HodgeCircle

open Module TensorProduct Mumford.PowerTensorCoordinates Mumford.AbelianPowerHodge
open Mumford.QuaternionTriple Mumford.QuaternionTensor Mumford.QuaternionMatrixDescent
open Mumford.QuadraticSemilinearDescent Mumford.Contractions
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM ScalarDescent.CM
open scoped TensorProduct

noncomputable section

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {U V : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]

private theorem baseChange_equiv_conjugation (e : U ≃ₗ[ℚ] V) (σ : ℂ ≃ₐ[ℚ] ℂ) (v : Complexification U) :
    e.baseChange ℚ ℂ _ _ (scalarConjugate ℚ ℂ U σ v) =
      scalarConjugate ℚ ℂ V σ (e.baseChange ℚ ℂ _ _ v) := by
  induction v using TensorProduct.inductionOn with
  | tmul s x => rfl
  | add v w hv hw => simp only [map_add, hv, hw]

variable {K E F : Type*} [Field K] [Field E] [Field F]
  [Algebra ℚ K] [Algebra ℚ E] [Algebra ℚ F] [Algebra K E] [Algebra K ℂ] [Algebra F E]
  [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ]
  [FiniteDimensional ℚ K] [FiniteDimensional K E] [Algebra.IsSeparable K E]

omit [IsScalarTower ℚ K E] in
/-- The rational Betti comparison determines the split word basis. Its
coefficient action has exactly the arithmetic quaternion gauges with the
permutation induced on the embeddings of the cubic ground field. -/
theorem exists_quaternion_word_coefficient_action
    (g : K ≃ₐ[ℚ] K) (J : TensorModule K E →ₛₗ[g.toRingHom] TensorModule K E)
    (hJ : Function.Involutive J) (hK : finrank ℚ K = 2) (a : K) (ha : a ≠ 0) (hga : g a = -a)
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (hE : finrank K E = 3)
    (e : U ≃ₗ[ℚ] fixedVectors g J)
    (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hLabels : ∀ i x, labels i x = τ i (algebraMap F E x))
    (t : ℂ ≃ₐ[ℚ] ℂ) (hg : g ≠ 1)
    (ht : ∀ x : K, t (algebraMap K ℂ x) = algebraMap K ℂ (g x))
    (htFix : ∀ i (x : F), t (labels i x) = labels i x)
    (B : Fin 3 → ℂ) (hB : ∀ j, B j ≠ 0) (n : ℂ) (hn : n ≠ 0)
    (hNorm : ∀ (w : TensorModule K E), quadraticOperator t.toRingEquiv B (QuaternionSector.sectorCoordinates τ w) =
      n • QuaternionSector.sectorCoordinates τ (J w)) :
    let d := Basis.ofEquivFun ((e.baseChange ℚ ℂ _ _).trans (rationalWordEquiv g J hJ hK a ha hga τ hE))
    ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ (G : Fin 3 → (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (c : ℂ), c ≠ 0 ∧
      ∀ v, d.equivFun (scalarConjugate ℚ ℂ U σ v) = c •
        coordinateCoefficientTransport σ.toRingEquiv (embeddingPermutation labels σ) G (d.equivFun v) := by
  dsimp only
  intro σ
  obtain ⟨π,G,c,hπ,hc,hWord⟩ :=
    rationalWordEquiv_coordinate_transport g J hJ hK a ha hga τ hE labels hLabels t σ hg ht htFix B hB n hn hNorm
  have hLabels' : π = embeddingPermutation labels σ := by
    apply Equiv.ext
    intro i
    apply labels.injective
    ext x
    simpa [embeddingPermutation] using hπ i x
  subst π
  refine ⟨G,c,hc,fun v => ?_⟩
  simp only [Basis.equivFun_ofEquivFun, LinearEquiv.trans_apply, baseChange_equiv_conjugation]
  exact hWord (e.baseChange ℚ ℂ _ _ v)

#print axioms exists_quaternion_word_coefficient_action

/-- The exact arithmetic gauges on first cohomology give the three
semilinear split factor actions required for the cycle theorem. -/
theorem factor_transports_of_quaternion_word_action
    (b : Basis FactorWord ℂ (Complexification U)) (π : (ℂ ≃ₐ[ℚ] ℂ) → Equiv.Perm (Fin 3))
    (hWord : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ (G : Fin 3 → (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (c : ℂ), c ≠ 0 ∧
      ∀ v, b.equivFun (scalarConjugate ℚ ℂ U σ v) =
        c • coordinateCoefficientTransport σ.toRingEquiv (π σ) G (b.equivFun v)) :
    ∃ φ : (ℂ ≃ₐ[ℚ] ℂ) → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ ≃+* Matrix (Fin 2) (Fin 2) ℂ,
      (∀ σ j (a : ℂ), φ σ j (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) a) =
        algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (σ a)) ∧
      ∀ σ i (M : Matrix (Fin 2) (Fin 2) ℂ) v,
        scalarConjugate ℚ ℂ U σ (factorwiseAction (singleWordBasis b) (oneFactorMatrix i M) v) =
          factorwiseAction (singleWordBasis b) (oneFactorMatrix (π σ i) (φ σ (π σ i) M))
            (scalarConjugate ℚ ℂ U σ v) := by
  choose G c hc hCoord using hWord
  let φ (σ : ℂ ≃ₐ[ℚ] ℂ) (j : Fin 3) := factorCoefficientTransport σ.toRingEquiv (G σ j)
  exact ⟨φ, fun σ j a => factorCoefficientTransport_scalar σ.toRingEquiv (G σ j) a,
    fun σ i M v => individual_factor_transport_of_quaternion_gauge b σ (π σ) (G σ) (c σ) (hCoord σ) i M v⟩

#print axioms factor_transports_of_quaternion_word_action

end

end Mumford.HodgeCircle
