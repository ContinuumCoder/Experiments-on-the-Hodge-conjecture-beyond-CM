import MumfordUpstream.NativeCubicExteriorCoordinates
import MumfordUpstream.MumfordNativeSplitGroup

/-! # The rational exterior comparison on the actual Betti product -/

namespace Mumford.QuaternionHodgeStructure

open Module Matrix OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open WeightOne.CM EmbeddingDecomposition.CM EmbeddingHodgeType.CM
open Mumford.AbelianPowerHodge Mumford.AbelianProducts
open Mumford.QuaternionMatrixDescent Mumford.QuaternionSector Mumford.QuaternionTensor Mumford.QuaternionTriple
open Mumford.QuadraticSemilinearDescent
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

private abbrev conj : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ

private theorem conjugateEmbedding_ne {K : Type} [Field K] [NumberField K] [Algebra ℚ K]
    [NumberField.IsCMField K] (σ : K →ₐ[ℚ] ℂ) : conjugateEmbedding σ ≠ σ := by
  intro h
  obtain ⟨x, hx⟩ := TypeHodgeStructure.CMEmbeddingType.exists_positive_im σ
  have he := congrArg (fun ρ : K →ₐ[ℚ] ℂ => (ρ x).im) h
  change -(σ x).im = (σ x).im at he
  linarith

variable {E K : Type} [Field E] [NumberField E] [Algebra ℚ E]
  [Field K] [NumberField K] [Algebra ℚ K] [NumberField.IsCMField K]
  [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ]
  [FiniteDimensional K E] [Algebra.IsSeparable K E]

variable {H : WeightOneHodgeStructure (E × E)} {ε : TypeHodgeStructure.CMEmbeddingType K}
  (B : CMKnownResults.CM.HodgeRealization H) (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)

private abbrev sourceH1 (j : Fin 5) :=
  (auxiliaryFactor B.abelianVariety R.abelianVariety j).variety.rationalCohomology 1

private abbrev labels (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) : Fin 3 → Emb E := fun i => (τ i).restrictScalars ℚ

private abbrev labelK : K →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ K ℂ

private def rationalExteriorWord (a : Basis (Fin 3) K E) (v : ∀ j, sourceH1 B R j) : TensorModule K E :=
  (∏ j : Fin 2, ellipticSlotComparison B R j (v (j.natAdd 3))) •
    cubicExteriorNorm a (fun j => sixfoldSlotComparison B R j (v (j.castAdd 2)))

private theorem positiveFormula_rational (a : Basis (Fin 3) K E) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (v : ∀ j, sourceH1 B R j) (w : Word) :
    (orientationMatrix a τ).det⁻¹ * splitExteriorWord B R (labels τ) (labelK (K := K)) w
        (fun j => (1 : ℂ) ⊗ₜ[ℚ] v j) = sectorCoordinates τ (rationalExteriorWord B R a v) w := by
  rw [splitExteriorWord_rational]
  let u : Fin 3 → E × E := fun j => sixfoldSlotComparison B R j (v (j.castAdd 2))
  let r : K := ∏ j : Fin 2, ellipticSlotComparison B R j (v (j.natAdd 3))
  let δ := (orientationMatrix a τ).det
  have hr : ∏ j : Fin 2, (labelK (K := K)) (ellipticSlotComparison B R j (v (j.natAdd 3))) =
      algebraMap K ℂ r := by
    exact (map_prod (algebraMap K ℂ) (fun j : Fin 2 => ellipticSlotComparison B R j (v (j.natAdd 3))) Finset.univ).symm
  rw [hr]
  change δ⁻¹ * ((binaryEvaluationMatrix τ w u).det * algebraMap K ℂ r) = (sectorCoordinateMap τ (r • cubicExteriorNorm a u)) w
  rw [← sectorCoordinates_cubicExteriorNorm a τ u w, map_smul, Pi.smul_apply]
  rw [Algebra.smul_def]
  change δ⁻¹ * ((δ * sectorCoordinates τ (cubicExteriorNorm a u) w) * algebraMap K ℂ r) =
    algebraMap K ℂ r * sectorCoordinates τ (cubicExteriorNorm a u) w
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (orientationMatrix_det_ne_zero a τ), one_mul, mul_comm]

/-- The complex coordinates of the exterior comparison in both quadratic
orientations, expressed in the native rational target marking. -/
def exteriorComparisonCoordinates (a : Basis (Fin 3) K E) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (b : Fin 3 → ℂ) (n : ℂ) : MultilinearMap (by first | exact RingHom.id ℂ | exact ℂ) (fun j => Complexification (sourceH1 B R j)) (Word → ℂ) :=
  let δ := (orientationMatrix a τ).det
  MultilinearMap.pi fun w => δ⁻¹ • splitExteriorWord B R (labels τ) (labelK (K := K)) w +
    (n⁻¹ * weight b w * (conj δ)⁻¹) • splitExteriorWord B R (fun j => conjugateEmbedding (labels τ j))
      (conjugateEmbedding (labelK (K := K))) (complement w)

private theorem exteriorComparisonCoordinates_rational (a : Basis (Fin 3) K E) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (g : K ≃ₐ[ℚ] K) (J : TensorModule K E →ₛₗ[g.toRingHom] TensorModule K E)
    (b : Fin 3 → ℂ) (n : ℂ) (hn : n ≠ 0)
    (hJ : ∀ w, quadraticOperator conj.toRingEquiv b (sectorCoordinates τ w) = n • sectorCoordinates τ (J w))
    (v : ∀ j, sourceH1 B R j) :
    exteriorComparisonCoordinates B R a τ b n (fun j => (1 : ℂ) ⊗ₜ[ℚ] v j) =
      sectorCoordinates τ (rationalExteriorWord B R a v + J (rationalExteriorWord B R a v)) := by
  let u := rationalExteriorWord B R a v
  let δ := (orientationMatrix a τ).det
  let S (w : Word) := splitExteriorWord B R (labels τ) (labelK (K := K)) w (fun j => (1 : ℂ) ⊗ₜ[ℚ] v j)
  have hS (w : Word) : δ⁻¹ * S w = sectorCoordinates τ u w := positiveFormula_rational B R a τ v w
  have hNeg (w : Word) : ((conj δ)⁻¹ * splitExteriorWord B R
      (fun j => conjugateEmbedding (labels τ j)) (conjugateEmbedding (labelK (K := K))) w
      (fun j => (1 : ℂ) ⊗ₜ[ℚ] v j)) = conj (sectorCoordinates τ u w) := by
    rw [← splitExteriorWord_rational_conjugate, ← hS, map_mul, map_inv₀]
  funext w
  have hq := congrFun (hJ u) w
  simp only [quadraticOperator, tensorSecondGenerator_mulVec, Pi.smul_apply, smul_eq_mul] at hq
  change weight b w * conj (sectorCoordinates τ u (complement w)) = _ at hq
  simp only [exteriorComparisonCoordinates, MultilinearMap.pi_apply, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]
  change δ⁻¹ * S w + (n⁻¹ * weight b w * (conj δ)⁻¹) * _ = (sectorCoordinateMap τ (u + J u)) w
  rw [map_add, Pi.add_apply, hS, mul_assoc, hNeg, mul_assoc, hq, inv_mul_cancel_left₀ hn]
  rfl

/-- The exterior determinant and its conjugate give an actual rational
Betti map on the native fivefold product. Its positively labelled words
map to the chosen (H^1) marking with the nonzero orientation scalar. -/
theorem exists_rational_exteriorComparison_on_marked_words
    (a : Basis (Fin 3) K E) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (A : AbelianVariety) (d : Basis Word ℂ (Complexification (A.variety.rationalCohomology 1)))
    (g : K ≃ₐ[ℚ] K) (J : TensorModule K E →ₛₗ[g.toRingHom] TensorModule K E)
    (hi : Function.Involutive J) (e : A.variety.rationalCohomology 1 ≃ₗ[ℚ] fixedVectors g J)
    (hd : ∀ w : fixedVectors g J, d.equivFun ((1 : ℂ) ⊗ₜ[ℚ] e.symm w) = sectorCoordinates τ w.val)
    (b : Fin 3 → ℂ) (n : ℂ) (hn : n ≠ 0)
    (hJ : ∀ w, quadraticOperator conj.toRingEquiv b (sectorCoordinates τ w) = n • sectorCoordinates τ (J w)) :
    ∃ f : (auxiliaryProduct B.abelianVariety R.abelianVariety).variety.rationalCohomology 5 →ₗ[ℚ]
      A.variety.rationalCohomology 1,
      (∀ v : ∀ j, Complexification (sourceH1 B R j), d.equivFun ((f.baseChange ℂ)
        (nativeH1ProductClass ℂ 4 (auxiliaryFactor B.abelianVariety R.abelianVariety) v)) =
        exteriorComparisonCoordinates B R a τ b n v) ∧
      ∀ w : Word, (f.baseChange ℂ) (nativeH1ProductClass ℂ 4 (auxiliaryFactor B.abelianVariety R.abelianVariety)
        (fun j => markedAuxiliarySlotFamily H B (labels τ) ε R labelK j (Fin.append w (fun _ : Fin 2 => 0) j))) =
        (orientationMatrix a τ).det⁻¹ • d w := by
  let N := d.equivFun.symm.toLinearMap.compMultilinearMap (exteriorComparisonCoordinates B R a τ b n)
  let toFixed (w : TensorModule K E) : fixedVectors g J := ⟨w + J w, by
    apply (mem_fixedVectors g J _).mpr
    rw [map_add, hi, add_comm]⟩
  let rationalValue (v : ∀ j, sourceH1 B R j) := e.symm (toFixed (rationalExteriorWord B R a v))
  have hR (v : ∀ j, sourceH1 B R j) :
      N (fun j => (1 : ℂ) ⊗ₜ[ℚ] v j) = (1 : ℂ) ⊗ₜ[ℚ] rationalValue v := by
    apply d.equivFun.injective
    rw [hd]
    change d.equivFun (d.equivFun.symm (exteriorComparisonCoordinates B R a τ b n (fun j => (1 : ℂ) ⊗ₜ[ℚ] v j))) = _
    rw [LinearEquiv.apply_symm_apply]
    exact exteriorComparisonCoordinates_rational B R a τ g J b n hn hJ v
  obtain ⟨f,hf⟩ := exists_rational_map_on_native_product_words ℂ 4
    (auxiliaryFactor B.abelianVariety R.abelianVariety) N rationalValue hR
  refine ⟨f, fun v => ?_, fun w => ?_⟩
  · calc
      _ = d.equivFun (N v) := congrArg d.equivFun (hf v)
      _ = _ := d.equivFun.apply_symm_apply _
  refine (hf (fun j => markedAuxiliarySlotFamily H B (labels τ) ε R labelK j
    (Fin.append w (fun _ : Fin 2 => 0) j))).trans ?_
  classical
  apply d.equivFun.injective
  simp only [N, LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, map_smul]
  funext j
  have hlabels : Function.Injective (labels τ) := by
    intro j k he
    apply τ.injective
    ext x
    exact congrArg (fun f : Emb E => f x) he
  have hdword : d.equivFun (d w) j = if j = w then 1 else 0 := by
    change d.repr (d w) j = _
    simp [Basis.repr_self, Finsupp.single_apply, eq_comm]
  simp only [exteriorComparisonCoordinates, MultilinearMap.pi_apply, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul, Pi.smul_apply, hdword]
  rw [splitExteriorWord_marked B R _ _ _ _ hlabels (fun _ => rfl),
    splitExteriorWord_marked B R _ _ _ _ hlabels (fun h => (conjugateEmbedding_ne labelK h).elim)]
  simp only [conjugateEmbedding_ne labelK, false_and, ite_false, true_and, mul_zero, add_zero]

#print axioms exists_rational_exteriorComparison_on_marked_words

section MarkedVectors

variable [NumberField.IsCMField E]

private abbrev markedHodge (m : MarkedPeriod E) :=
  hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem

/-- The rational comparison evaluates on positively oriented decomposable
vectors by their tensor coordinates, with the same normalization as on
the eight basis words. -/
theorem exteriorComparisonCoordinates_marked_vectors
    (m : MarkedPeriod E) (B₀ : CMKnownResults.CM.HodgeRealization (markedHodge m))
    (a : Basis (Fin 3) K E) (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (b : Fin 3 → ℂ) (n : ℂ)
    (x : Fin 3 → ℂ × ℂ) :
    exteriorComparisonCoordinates B₀ R a τ b n
      (orientedMarkedAuxiliarySlots m B₀ (labels τ) ε R labelK true x) =
        (orientationMatrix a τ).det⁻¹ • (fun w => ∏ i, (![ (x i).1, (x i).2] : Fin 2 → ℂ) (w i)) := by
  classical
  funext w
  have hlabels : Function.Injective (labels τ) := by
    intro j k he
    apply τ.injective
    ext x
    exact congrArg (fun f : Emb E => f x) he
  simp only [exteriorComparisonCoordinates, MultilinearMap.pi_apply, _root_.add_apply,
    _root_.smul_apply, Pi.smul_apply]
  rw [splitExteriorWord_marked_vectors R m B₀ _ _ _ _ hlabels (fun _ => rfl),
    splitExteriorWord_marked_vectors R m B₀ _ _ _ _ hlabels
      (fun h => (conjugateEmbedding_ne labelK h).elim)]
  simp only [conjugateEmbedding_ne labelK, ite_true, ite_false, smul_zero, add_zero]

#print axioms exteriorComparisonCoordinates_marked_vectors

end MarkedVectors

section Corestriction

variable {F : Type} [Field F] [NumberField F] [Algebra ℚ F] [NumberField.IsTotallyReal F]
  [NumberField.IsCMField E] [Algebra F E] [IsScalarTower ℚ F E]

/-- In the original quaternion marking the same determinant constructs
the actual rational map from the normalized exterior words to the fourfold. -/
theorem exists_rational_nativeCorestriction_exteriorMap
    (hK : finrank ℚ K = 2) (hE : finrank K E = 3) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (realLabels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hLabels : ∀ i x, realLabels i x = τ i (algebraMap F E x))
    (b : F) (hb : b ≠ 0) (z : K) (hz : z ≠ 0) (hn : Algebra.norm ℚ z = Algebra.norm ℚ b)
    (a : K) (ha : a ≠ 0) (hga : TraceForm.cmFieldConjugation K a = -a)
    (A : AbelianVariety) (e : A.variety.rationalCohomology 1 ≃ₗ[ℚ]
      fixedVectors (TraceForm.cmFieldConjugation K) (cmNormalizedQuaternionTensor τ b z)) :
    ∃ f : (auxiliaryProduct B.abelianVariety R.abelianVariety).variety.rationalCohomology 5 →ₗ[ℚ]
      A.variety.rationalCohomology 1,
      (∀ v : ∀ j, Complexification (sourceH1 B R j),
        (nativeCorestrictionWordBasis hK hE τ realLabels hLabels b hb z hz hn a ha hga A e).equivFun
          ((f.baseChange ℂ) (nativeH1ProductClass ℂ 4 (auxiliaryFactor B.abelianVariety R.abelianVariety) v)) =
        exteriorComparisonCoordinates B R (Module.finBasisOfFinrankEq K E hE) τ
          (fun i => τ i (algebraMap F E b)) (algebraMap K ℂ z) v) ∧
      ∃ s : ℂ, s ≠ 0 ∧ ∀ w : Word, (f.baseChange ℂ) (nativeH1ProductClass ℂ 4
        (auxiliaryFactor B.abelianVariety R.abelianVariety)
        (fun j => markedAuxiliarySlotFamily H B (labels τ) ε R labelK j (Fin.append w (fun _ : Fin 2 => 0) j))) =
        s • nativeCorestrictionWordBasis hK hE τ realLabels hLabels b hb z hz hn a ha hga A e w := by
  let x := Module.finBasisOfFinrankEq K E hE
  let d := nativeCorestrictionWordBasis hK hE τ realLabels hLabels b hb z hz hn a ha hga A e
  let g := TraceForm.cmFieldConjugation K
  let J := cmNormalizedQuaternionTensor τ b z
  have hJ := cmNormalizedQuaternionTensor_comparison hK τ realLabels hLabels b hb z hz hn
  have hd (w : fixedVectors g J) : d.equivFun ((1 : ℂ) ⊗ₜ[ℚ] e.symm w) = sectorCoordinates τ w.val := by
    simp only [d, nativeCorestrictionWordBasis, Basis.equivFun_ofEquivFun, LinearEquiv.trans_apply,
      LinearEquiv.baseChange_tmul, LinearEquiv.apply_symm_apply, rationalWordEquiv_tmul, one_smul]
  obtain ⟨f,hf,hMark⟩ := exists_rational_exteriorComparison_on_marked_words B R x τ A d g J hJ.1 e hd
    (fun i => τ i (algebraMap F E b)) (algebraMap K ℂ z) ((map_ne_zero (algebraMap K ℂ)).mpr hz) hJ.2
  exact ⟨f, hf, (orientationMatrix x τ).det⁻¹, inv_ne_zero (orientationMatrix_det_ne_zero x τ), hMark⟩

#print axioms exists_rational_nativeCorestriction_exteriorMap

end Corestriction

end

end Mumford.QuaternionHodgeStructure
