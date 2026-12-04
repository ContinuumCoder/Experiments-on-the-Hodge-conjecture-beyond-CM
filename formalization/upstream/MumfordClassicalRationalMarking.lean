import Mumford.QuaternionCorestrictionTensor
import MumfordUpstream.MumfordClassicalActiveWeil
import MumfordUpstream.QuaternionCMConjugation
import MumfordUpstream.QuaternionOriginalStandard
import MumfordUpstream.QuadraticCompanionDivisor

/-! From the classical split corestriction action to the original
rational Betti marking. -/

namespace Mumford.QuaternionMatrixDescent

open Module OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.QuaternionTriple Mumford.QuaternionTensor Mumford.QuaternionSector
open Mumford.QuadraticSemilinearDescent
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open Mumford.AbelianPowerHodge Mumford.HodgeCircle Mumford.QuaternionHodgeStructure
open Mumford.PowerTensorCoordinates (factorwiseAction)
open scoped MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {F K E : Type} [Field F] [NumberField F] [Algebra ℚ F] [NumberField.IsTotallyReal F]
  [Field K] [NumberField K] [Algebra ℚ K] [NumberField.IsCMField K]
  [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Algebra F E] [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ F E]
  [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ] [FiniteDimensional K E] [Algebra.IsSeparable K E]

local notation "γ" => TraceForm.cmFieldConjugation K
local notation "γE" => TraceForm.cmFieldConjugation E

private theorem sectorCoordinates_extension {L : Type*} [Field L] [Algebra K L]
    (τ : Fin 3 → E →ₐ[K] L) (τC : Fin 3 → E →ₐ[K] ℂ) (c : L →ₐ[K] ℂ)
    (hc : ∀ i x, τC i x = c (τ i x)) (v : TensorModule K E) (w : Word) :
    sectorCoordinates τC v w = c (sectorCoordinates τ v w) := by
  obtain ⟨i, hi⟩ := wordEquiv.surjective w
  have hi' : words i = w := hi
  rw [← hi', sectorCoordinates_words, sectorCoordinates_words]
  fin_cases i <;> simp [sectorEntries, hc]

/-- For the classical real and CM embeddings, splitting the actual
corestriction tensor is equivalent to the quadratic norm condition. -/
theorem classical_corestriction_isMatrixRing_iff_norm
    {L : Type*} [Field L] [CharZero L] [Algebra ℚ L] [Algebra K L] [IsScalarTower ℚ K L]
    [IsAlgClosed L] [IsGalois K L]
    (hK : finrank ℚ K = 2) (hE : finrank K E = 3)
    (τ : Fin 3 ≃ (E →ₐ[K] L)) (labels : Fin 3 ≃ (F →ₐ[ℚ] L))
    (hLabels : ∀ i x, labels i x = τ i (algebraMap F E x))
    (t : L ≃+* L) (ht : ∀ x : K, algebraMap K L (γ x) = t (algebraMap K L x))
    (hτ : ∀ i x, τ i (γE x) = t (τ i x))
    (a₀ b : F) (r : L) (hr : r ≠ 0) (hb : b ≠ 0) (hrSq : ∀ i, labels i a₀ = r ^ 2)
    (τC : Fin 3 ≃ (E →ₐ[K] ℂ)) (labelsC : Fin 3 ≃ (F →ₐ[ℚ] ℂ))
    (hLabelsC : ∀ i x, labelsC i x = τC i (algebraMap F E x)) :
    Nonempty (corestrictionTensor τ labels a₀ b r hr hb hrSq t ≃+* Matrix (Fin 8) (Fin 8) ℚ) ↔
      ∃ z : K, z ≠ 0 ∧ Algebra.norm ℚ z = Algebra.norm ℚ b := by
  let : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  have hg : γ ≠ 1 := by
    intro e
    apply NumberField.IsCMField.complexConj_ne_one K
    apply AlgEquiv.ext
    intro x
    exact DFunLike.congr_fun e x
  let hs := cmConjugation_scalar_into_compositum (τC 0)
  have hsF (x : F) : γE (algebraMap F E x) = algebraMap F E x := by
    apply (τC 0).injective
    change τC 0 (γE (algebraMap F E x)) = τC 0 (algebraMap F E x)
    rw [show τC 0 (γE (algebraMap F E x)) = star (τC 0 (algebraMap F E x)) from
      TraceForm.cmFieldConjugation_embedding E ((τC 0).restrictScalars ℚ) _, ← hLabelsC]
    exact RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp
      (NumberField.IsTotallyReal.complexEmbedding_isReal (labelsC 0).toRingHom)) x
  exact corestrictionTensor_isMatrixRing_iff_norm τ labels a₀ b r hr hb hrSq t
    hK hE γ hg (TraceForm.cmFieldConjugation_involutive K) γE (TraceForm.cmFieldConjugation_involutive E)
    hs hsF (fun i x => (hLabels i x).symm) ht hτ

/-- A split descended tensor of quaternion algebras acting on the
original first Betti group determines its rational standard marking.
The quadratic norm witness, the marking and the coefficient-extension
formula for the action are obtained together. -/
theorem exists_classical_rational_corestriction_marking
    {L : Type*} [Field L] [CharZero L] [Algebra ℚ L] [Algebra K L] [IsScalarTower ℚ K L]
    [IsAlgClosed L] [IsGalois K L]
    (hK : finrank ℚ K = 2) (hE : finrank K E = 3)
    (τ : Fin 3 ≃ (E →ₐ[K] L)) (labels : Fin 3 ≃ (F →ₐ[ℚ] L))
    (hLabels : ∀ i x, labels i x = τ i (algebraMap F E x))
    (t : L ≃+* L) (ht : ∀ x : K, algebraMap K L (γ x) = t (algebraMap K L x))
    (hτ : ∀ i x, τ i (γE x) = t (τ i x))
    (a₀ b : F) (r : L) (hr : r ≠ 0) (hb : b ≠ 0) (hrSq : ∀ i, labels i a₀ = r ^ 2)
    (τC : Fin 3 ≃ (E →ₐ[K] ℂ)) (labelsC : Fin 3 ≃ (F →ₐ[ℚ] ℂ))
    (hLabelsC : ∀ i x, labelsC i x = τC i (algebraMap F E x))
    (c : L →ₐ[K] ℂ) (hc : ∀ i x, τC i x = c (τ i x))
    (A : AbelianVariety) (hA : A.variety.complexDimension = 4)
    (ρ : corestrictionTensor τ labels a₀ b r hr hb hrSq t →+* Module.End ℚ (A.variety.rationalCohomology 1))
    (hSplit : Nonempty (corestrictionTensor τ labels a₀ b r hr hb hrSq t ≃+* Matrix (Fin 8) (Fin 8) ℚ)) :
    let δ := (Mumford.QuadraticCompanion.chosenType hK (IsScalarTower.toAlgHom ℚ K ℂ)).imaginaryElement
    ∃ (z : K) (_hz : z ≠ 0) (_ : Algebra.norm ℚ z = Algebra.norm ℚ b),
      δ ≠ 0 ∧ γ δ = -δ ∧
      ∃ (f : corestrictionTensor τ labels a₀ b r hr hb hrSq t ≃+* commutingEnd γ (cmNormalizedQuaternionTensor τC b z))
        (e : A.variety.rationalCohomology 1 ≃ₗ[ℚ] fixedVectors γ (cmNormalizedQuaternionTensor τC b z)),
        (∀ (u : corestrictionTensor τ labels a₀ b r hr hb hrSq t) x,
          e (ρ u x) = restrictEnd γ (cmNormalizedQuaternionTensor τC b z) (f u) (e x)) ∧
        (∀ (u : corestrictionTensor τ labels a₀ b r hr hb hrSq t) x,
          sectorCoordinates τC (e (ρ u x)).val =
            ((conjugateTensorEquiv labels a₀ b r hr hb hrSq u.val).map c).mulVec
              (sectorCoordinates τC (e x).val)) := by
  let : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  let hs := cmConjugation_scalar_into_compositum (τC 0)
  let hNorm := (classical_corestriction_isMatrixRing_iff_norm hK hE τ labels hLabels t ht hτ
    a₀ b r hr hb hrSq τC labelsC hLabelsC).mp hSplit
  obtain ⟨z, hz, hn⟩ := hNorm
  let ε := Mumford.QuadraticCompanion.chosenType hK (IsScalarTower.toAlgHom ℚ K ℂ)
  let δ := ε.imaginaryElement
  have hδ : δ ≠ 0 := ε.imaginaryElement_ne_zero
  have hγδ : γ δ = -δ := ε.imaginaryElement_conjugate
  let B (i : Fin 3) := τ i (algebraMap F E b)
  let J := conjugateTensor γ γE hs (algebraMap F E b) (algebraMap ℚ K (Algebra.norm ℚ b))
  have hN : algebraMap K L (algebraMap ℚ K (Algebra.norm ℚ b)) = B 0 * B 1 * B 2 := by
    rw [← IsScalarTower.algebraMap_apply, Algebra.norm_eq_prod_embeddings (K := ℚ) (E := L) b]
    simp only [B, ← hLabels]
    exact ((Equiv.prod_comp labels (fun j => j b)).symm).trans (Fin.prod_univ_three _)
  have hJ (v : TensorModule K E) : sectorCoordinates τ (J v) = quadraticOperator t B (sectorCoordinates τ v) :=
    sectorCoordinates_conjugateTensor τ γ γE t hs ht hτ (algebraMap F E b) ((map_ne_zero _).mpr hb) _ hN v
  let f₀ := (corestrictionTensorOperators τ labels a₀ b r hr hb hrSq t).trans
    (operatorsEquivCommutingEnd τ hE γ J t B hJ)
  let f := f₀.trans ((RingEquiv.subringCongr (commutingEnd_smul γ J z⁻¹ (inv_ne_zero hz))).symm)
  let ρ' := ρ.comp f.symm.toRingHom
  have hJ' := (cmNormalizedQuaternionTensor_comparison hK τC labelsC hLabelsC b hb z hz hn).1
  obtain ⟨e, he⟩ := exists_original_period_comparison A hA γ (cmNormalizedQuaternionTensor τC b z) hJ' hK hE δ hδ hγδ ρ'
  have hEq (u : corestrictionTensor τ labels a₀ b r hr hb hrSq t) x :
      e (ρ u x) = restrictEnd γ (cmNormalizedQuaternionTensor τC b z) (f u) (e x) := by
    have hf := he (f u) x
    change e (ρ (f.symm (f u)) x) = _ at hf
    rwa [RingEquiv.symm_apply_apply] at hf
  refine ⟨z, hz, hn, hδ, hγδ, f, e, hEq, ?_⟩
  intro u x
  let op := corestrictionTensorOperators τ labels a₀ b r hr hb hrSq t u
  have hV : (e (ρ u x)).val = restrictOperators τ t B op (e x).val := by
    rw [hEq]
    rfl
  funext w
  rw [hV, sectorCoordinates_extension τ τC c hc,
    restrictOperators_coordinates]
  change c ((conjugateTensorEquiv labels a₀ b r hr hb hrSq u.val).mulVec (sectorCoordinates τ (e x).val) w) = _
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply,
    sectorCoordinates_extension τ τC c hc]

#print axioms exists_classical_rational_corestriction_marking

/-- The original split quaternion action and its active real Weil operator
produce the rational Betti marking and the Hodge-aligned auxiliary period.
Both the coefficient descent and the two Hodge lines are exact. -/
theorem exists_classical_compatible_marked_period
    {L ι : Type*} [Field L] [CharZero L] [Algebra ℚ L] [Algebra K L] [IsScalarTower ℚ K L]
    [IsAlgClosed L] [IsGalois K L] [Fintype ι]
    (hK : finrank ℚ K = 2) (hE : finrank K E = 3)
    (τ : Fin 3 ≃ (E →ₐ[K] L)) (labels : Fin 3 ≃ (F →ₐ[ℚ] L))
    (hLabels : ∀ i x, labels i x = τ i (algebraMap F E x))
    (t : L ≃+* L) (ht : ∀ x : K, algebraMap K L (γ x) = t (algebraMap K L x))
    (hτ : ∀ i x, τ i (γE x) = t (τ i x))
    (a₀ b : F) (r : L) (hr : r ≠ 0) (hb : b ≠ 0) (hrSq : ∀ i, labels i a₀ = r ^ 2)
    (τC : Fin 3 ≃ (E →ₐ[K] ℂ)) (labelsC : Fin 3 ≃ (F →ₐ[ℚ] ℂ))
    (hLabelsC : ∀ i x, labelsC i x = τC i (algebraMap F E x))
    (c : L →ₐ[K] ℂ) (hc : ∀ i x, τC i x = c (τ i x))
    (A : AbelianVariety) (hA : A.variety.complexDimension = 4)
    (ρ : corestrictionTensor τ labels a₀ b r hr hb hrSq t →+* Module.End ℚ (A.variety.rationalCohomology 1))
    (hSplit : Nonempty (corestrictionTensor τ labels a₀ b r hr hb hrSq t ≃+* Matrix (Fin 8) (Fin 8) ℚ))
    (op : ι → corestrictionTensor τ labels a₀ b r hr hb hrSq t) (coeff : ι → ℂ)
    (active : Fin 3) (W : SL(2, ℂ))
    (hRealSplit : 0 < (labelsC active b).re) (hCompact : ∀ i, i ≠ active → (labelsC i b).re < 0)
    (hCircle : weightOneAction (canonicalH1 A.variety) (Units.mk0 Complex.I Complex.I_ne_zero) =
      ∑ j, coeff j • (ρ (op j)).baseChange ℂ)
    (hMatrix : (∑ j, coeff j • (conjugateTensorEquiv labels a₀ b r hr hb hrSq (op j).val).map c) =
      tensorMatrix (oneFactorMatrix active W.val)) :
    ∃ (z : K) (hz : z ≠ 0) (hn : Algebra.norm ℚ z = Algebra.norm ℚ b)
      (a : K) (ha : a ≠ 0) (hga : γ a = -a)
      (e : A.variety.rationalCohomology 1 ≃ₗ[ℚ] fixedVectors γ (cmNormalizedQuaternionTensor τC b z))
      (m : MarkedPeriod E),
      weightOneAction (canonicalH1 A.variety) (Units.mk0 Complex.I Complex.I_ne_zero) = factorwiseAction
        (singleWordBasis (nativeCorestrictionWordBasis hK hE τC labelsC hLabelsC b hb z hz hn a ha hga A e))
        (oneFactorMatrix active W.val) ∧
      m.active = (τC active).restrictScalars ℚ ∧ m.η = -(algebraMap F E b * m.ξ) ∧
      (∀ i, m.orient ((τC i).restrictScalars ℚ) = true) ∧
      (∀ i, i ≠ active → m.holomorphicAt ((τC i).restrictScalars ℚ) = ⊥ ∧
        m.antiholomorphicAt ((τC i).restrictScalars ℚ) = ⊤) ∧
      (∀ x ∈ m.holomorphicAt m.active, W.val.mulVec ![x.1, x.2] = Complex.I • ![x.1, x.2]) ∧
      (∀ x ∈ m.antiholomorphicAt m.active, W.val.mulVec ![x.1, x.2] = -Complex.I • ![x.1, x.2]) := by
  let a := (Mumford.QuadraticCompanion.chosenType hK (IsScalarTower.toAlgHom ℚ K ℂ)).imaginaryElement
  obtain ⟨z, hz, hn, ha, hga, _, e, _, hCoordinates⟩ := exists_classical_rational_corestriction_marking
    hK hE τ labels hLabels t ht hτ a₀ b r hr hb hrSq τC labelsC hLabelsC c hc A hA ρ hSplit
  have hW := native_weil_of_classical_operators hK hE τC labelsC hLabelsC b hb z hz hn a ha hga A e
    (fun j => ρ (op j)) (fun j => (conjugateTensorEquiv labels a₀ b r hr hb hrSq (op j).val).map c)
    coeff active W (fun j => hCoordinates (op j)) hCircle hMatrix
  obtain ⟨m, hm⟩ := markedPeriod_of_native_weil hK hE τC labelsC hLabelsC b hb z hz hn a ha hga A e
    active W hW hRealSplit hCompact
  exact ⟨z, hz, hn, a, ha, hga, e, m, hW, hm⟩

#print axioms exists_classical_compatible_marked_period

end

end Mumford.QuaternionMatrixDescent
