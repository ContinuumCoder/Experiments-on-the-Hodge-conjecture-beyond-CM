import MumfordUpstream.NativeLabeledCubeProjector
import MumfordUpstream.QuadraticCompanionDivisor
import MumfordUpstream.NativeAuxiliaryEmbeddingBasis

/-! # The projected words in the actual rational normalized source -/

namespace Mumford.QuaternionHodgeStructure

open Module OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open WeightOne.CM EmbeddingDecomposition.CM EmbeddingHodgeType.CM
open Mumford.AbelianProducts Mumford.QuaternionTriple
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {E K : Type} [Field E] [NumberField E] [Algebra ℚ E]
  [Field K] [NumberField K] [Algebra ℚ K] [NumberField.IsCMField K]
  [Algebra K E] [IsScalarTower ℚ K E]

private abbrev markedHodge [NumberField.IsCMField E] (m : MarkedPeriod E) :=
  hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem

private def sixfoldQuadraticEnd (B R : AbelianVariety)
    (eB : E →ₐ[ℚ] RationalGroupEnd B) (eR : K →ₐ[ℚ] RationalGroupEnd R)
    (j : Fin 5) : K →ₐ[ℚ] RationalGroupEnd (auxiliaryFactor B R j) := by
  let e := eB.comp (IsScalarTower.toAlgHom ℚ K E)
  refine Fin.cases e (fun j => ?_) j
  refine Fin.cases e (fun j => ?_) j
  refine Fin.cases e (fun j => ?_) j
  refine Fin.cases eR (fun j => ?_) j
  exact Fin.cases eR (fun j => j.elim0) j

private def sixfoldSexticEnd (B R : AbelianVariety)
    (eB : E →ₐ[ℚ] RationalGroupEnd B) (j : Fin 5) :
    j ∈ sixfoldPositions → E →ₐ[ℚ] RationalGroupEnd (auxiliaryFactor B R j) := by
  refine Fin.cases (fun _ => eB) (fun j => ?_) j
  refine Fin.cases (fun _ => eB) (fun j => ?_) j
  refine Fin.cases (fun _ => eB) (fun j => ?_) j
  refine Fin.cases (fun h => False.elim (by simpa [sixfoldPositions] using h)) (fun j => ?_) j
  exact Fin.cases (fun h => False.elim (by simpa [sixfoldPositions] using h)) (fun j => j.elim0) j

private theorem marked_sixfold_eigen (H : WeightOneHodgeStructure (E × E))
    (B : CMKnownResults.CM.HodgeRealization H) (σ : Emb E) (a : E) (i : Fin 2) :
    (sixfoldBettiAction E H B a).baseChange ℂ (markedSixfoldEigenvector H B σ i) =
      σ a • markedSixfoldEigenvector H B σ i := by
  classical
  apply (realizationCoordinateEquiv H B).injective
  funext τ
  simp only [map_smul, Pi.smul_apply, realizationCoordinateEquiv_apply, realizationCoordinates_scalar,
    markedSixfoldEigenvector_coordinates, Pi.single_apply]
  split <;> simp_all

private theorem marked_elliptic_eigen (ε : TypeHodgeStructure.CMEmbeddingType K)
    (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (σ : K →ₐ[ℚ] ℂ) (a : K) :
    (Mumford.QuadraticCompanion.bettiScalar ε R a).baseChange ℂ (markedEllipticEigenvector ε R σ 0) =
      σ a • markedEllipticEigenvector ε R σ 0 := by
  classical
  let ex := (R.comparison.symm.baseChange ℚ ℂ _ _).trans (fieldComplexificationEquiv K)
  apply ex.injective
  funext τ
  change Mumford.QuadraticCompanion.ellipticBettiEvaluation ε R τ
    ((Mumford.QuadraticCompanion.bettiScalar ε R a).baseChange ℂ (markedEllipticEigenvector ε R σ 0)) =
      Mumford.QuadraticCompanion.ellipticBettiEvaluation ε R τ (σ a • markedEllipticEigenvector ε R σ 0)
  have h := LinearMap.congr_fun (Mumford.QuadraticCompanion.ellipticBettiEvaluation_scalar ε R τ a)
    (markedEllipticEigenvector ε R σ 0)
  rw [LinearMap.comp_apply, LinearMap.smul_apply] at h
  rw [h, map_smul, markedEllipticEigenvector_coordinates]
  simp only [twoEllipticEmbeddings, Matrix.cons_val_zero, Pi.single_apply]
  by_cases he : τ = σ
  · subst τ
    simp
  · simp [he, Ne.symm he]

section MarkedPeriod

variable [NumberField.IsCMField E]

/-- The normalized source on the two actual abelian realizations is
defined over the rationals. Its complexification contains the projected
marked words of the original comparison with no lift hypothesis. -/
theorem exists_native_marked_cube_lifts (m : MarkedPeriod E)
    (B : CMKnownResults.CM.HodgeRealization (markedHodge m))
    {ε : TypeHodgeStructure.CMEmbeddingType K} (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (labels : Fin 3 → Emb E) (hlabels : Function.Injective labels)
    (σ : K →ₐ[ℚ] ℂ) (hσ : ∀ i (a : K), labels i (algebraMap K E a) = σ a)
    (n : ℕ) (hn : 5 + n = 2 * (auxiliaryProduct B.abelianVariety R.abelianVariety).variety.complexDimension) :
    let P := (auxiliaryProduct B.abelianVariety R.abelianVariety).variety
    let A := auxiliaryFactor B.abelianVariety R.abelianVariety
    ∃ D : Module.End ℚ (P.rationalCohomology 5),
      ∀ w : Word, ∃ u : Complexification (nativeWordImage 4 A D),
        ((nativeWordImage 4 A D).subtype.baseChange ℂ) u =
          (nativeCubeAverage B.abelianVariety R.abelianVariety).baseChange ℂ
            (nativeH1ProductClass ℂ 4 A (fun j =>
              markedAuxiliarySlotFamily (markedHodge m) B labels ε R σ j
                (Fin.append w (fun _ : Fin 2 => 0) j))) := by
  classical
  let A := auxiliaryFactor B.abelianVariety R.abelianVariety
  obtain ⟨eB,hB,_⟩ := abelianRealization_compositum_action E m.holomorphicAt m.antiholomorphicAt
    m.complementary m.conjugate_mem B
  obtain ⟨eR,hR,_⟩ := Mumford.QuadraticCompanion.abelianRealization_quadratic_action ε R
  let ρ := sixfoldQuadraticEnd B.abelianVariety R.abelianVariety eB eR
  let θ := sixfoldSexticEnd B.abelianVariety R.abelianVariety eB
  let l : Fin 5 → Emb E := Fin.append labels (fun _ : Fin 2 => labels 0)
  obtain ⟨D,hD⟩ := exists_native_labeled_cube_projector B.abelianVariety R.abelianVariety ρ θ n hn
  refine ⟨D, fun w => ?_⟩
  let v := fun j => markedAuxiliarySlotFamily (markedHodge m) B labels ε R σ j
    (Fin.append w (fun _ : Fin 2 => 0) j)
  have hvₖ (i : Fin 5) (a : K) :
      (MulOpposite.unop (rationalGroupEndH1 (A i) (ρ i a))).baseChange ℂ (v i) = σ a • v i := by
    fin_cases i
    · change (MulOpposite.unop (rationalGroupEndH1 B.abelianVariety (eB (algebraMap K E a)))).baseChange ℂ
        (markedSixfoldEigenvector _ B (labels 0) (w 0)) = _
      rw [hB, MulOpposite.unop_op, marked_sixfold_eigen, hσ] <;> rfl
    · change (MulOpposite.unop (rationalGroupEndH1 B.abelianVariety (eB (algebraMap K E a)))).baseChange ℂ
        (markedSixfoldEigenvector _ B (labels 1) (w 1)) = _
      rw [hB, MulOpposite.unop_op, marked_sixfold_eigen, hσ] <;> rfl
    · change (MulOpposite.unop (rationalGroupEndH1 B.abelianVariety (eB (algebraMap K E a)))).baseChange ℂ
        (markedSixfoldEigenvector _ B (labels 2) (w 2)) = _
      rw [hB, MulOpposite.unop_op, marked_sixfold_eigen, hσ] <;> rfl
    · change (MulOpposite.unop (rationalGroupEndH1 R.abelianVariety (eR a))).baseChange ℂ
        (markedEllipticEigenvector ε R σ 0) = _
      rw [hR, MulOpposite.unop_op, marked_elliptic_eigen] <;> rfl
    · change (MulOpposite.unop (rationalGroupEndH1 R.abelianVariety (eR a))).baseChange ℂ
        (markedEllipticEigenvector ε R σ 0) = _
      rw [hR, MulOpposite.unop_op, marked_elliptic_eigen] <;> rfl
  have hvₑ (i : Fin 5) (hi : i ∈ sixfoldPositions) (a : E) :
      (MulOpposite.unop (rationalGroupEndH1 (A i) (θ i hi a))).baseChange ℂ (v i) = l i a • v i := by
    fin_cases i
    · change (MulOpposite.unop (rationalGroupEndH1 B.abelianVariety (eB a))).baseChange ℂ
        (markedSixfoldEigenvector _ B (labels 0) (w 0)) = _
      rw [hB, MulOpposite.unop_op, marked_sixfold_eigen] <;> rfl
    · change (MulOpposite.unop (rationalGroupEndH1 B.abelianVariety (eB a))).baseChange ℂ
        (markedSixfoldEigenvector _ B (labels 1) (w 1)) = _
      rw [hB, MulOpposite.unop_op, marked_sixfold_eigen] <;> rfl
    · change (MulOpposite.unop (rationalGroupEndH1 B.abelianVariety (eB a))).baseChange ℂ
        (markedSixfoldEigenvector _ B (labels 2) (w 2)) = _
      rw [hB, MulOpposite.unop_op, marked_sixfold_eigen] <;> rfl
    · exact False.elim ((by decide : ¬ (3 : Fin 5) ∈ sixfoldPositions) hi)
    · exact False.elim ((by decide : ¬ (4 : Fin 5) ∈ sixfoldPositions) hi)
  have he := hD (fun _ => σ) l v hvₖ hvₑ
  have hl : Function.Injective (fun i : Fin 3 => l (i.castAdd 2)) := by
    simpa only [l, Fin.append_left] using hlabels
  rw [if_pos ⟨fun _ => rfl, hl⟩] at he
  obtain ⟨u, hu⟩ := nativeWordImage_exists_lift 4 A D v
  exact ⟨u, hu.trans he⟩

#print axioms exists_native_marked_cube_lifts

/-- The image of the three field-label projectors in the actual
Künneth component has an explicit complex spanning set. The generators
use precisely the embedding tuples satisfying the normalized-cube
criterion. -/
theorem exists_native_marked_cube_spanned_by_embedding_words (m : MarkedPeriod E)
    (B : CMKnownResults.CM.HodgeRealization (markedHodge m))
    {ε : TypeHodgeStructure.CMEmbeddingType K} (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (n : ℕ) (hn : 5 + n = 2 * (auxiliaryProduct B.abelianVariety R.abelianVariety).variety.complexDimension) :
    let P := (auxiliaryProduct B.abelianVariety R.abelianVariety).variety
    let A := auxiliaryFactor B.abelianVariety R.abelianVariety
    let b := auxiliaryEmbeddingBasis (markedHodge m) B ε R
    ∃ D : Module.End ℚ (P.rationalCohomology 5),
      ((nativeWordImage 4 A D).subtype.baseChange ℂ).range =
        Submodule.span ℂ (Set.range fun u : {u : (∀ j, auxiliaryEmbeddingIndex E K j) //
            auxiliaryEmbeddingLabelsCompatible u} =>
          (nativeCubeAverage B.abelianVariety R.abelianVariety).baseChange ℂ
            (nativeH1ProductClass ℂ 4 A (fun j => b j (u.val j)))) := by
  classical
  let H := markedHodge m
  let A := auxiliaryFactor B.abelianVariety R.abelianVariety
  let b := auxiliaryEmbeddingBasis H B ε R
  obtain ⟨eB,hB,_⟩ := abelianRealization_compositum_action E m.holomorphicAt m.antiholomorphicAt
    m.complementary m.conjugate_mem B
  obtain ⟨eR,hR,_⟩ := Mumford.QuadraticCompanion.abelianRealization_quadratic_action ε R
  let ρ := sixfoldQuadraticEnd B.abelianVariety R.abelianVariety eB eR
  let θ := sixfoldSexticEnd B.abelianVariety R.abelianVariety eB
  obtain ⟨D,hD⟩ := exists_native_labeled_cube_projector B.abelianVariety R.abelianVariety ρ θ n hn
  refine ⟨D, nativeWordImage_complexification_eq_span_selected 4 A D
    (nativeCubeAverage B.abelianVariety R.abelianVariety) b auxiliaryEmbeddingLabelsCompatible ?_⟩
  intro u
  let v := fun j => b j (u j)
  let σ := auxiliaryQuadraticLabels u
  let l := auxiliarySexticLabels u
  let τ := Fin.append l (fun _ : Fin 2 => l 0)
  have hs (x : Emb E × Fin 2) (a : E) :
      (MulOpposite.unop (rationalGroupEndH1 B.abelianVariety (eB a))).baseChange ℂ
          (sixfoldEmbeddingBasis H B x) = x.1 a • sixfoldEmbeddingBasis H B x := by
    rcases x with ⟨φ,j⟩
    rw [hB, MulOpposite.unop_op, sixfoldEmbeddingBasis_apply]
    exact marked_sixfold_eigen H B φ a j
  have he (φ : K →ₐ[ℚ] ℂ) (a : K) :
      (MulOpposite.unop (rationalGroupEndH1 R.abelianVariety (eR a))).baseChange ℂ
        (ellipticEmbeddingBasis ε R φ) = φ a • ellipticEmbeddingBasis ε R φ := by
    have hv : ellipticEmbeddingBasis ε R φ = markedEllipticEigenvector ε R φ 0 :=
      ellipticEmbeddingBasis_apply ε R φ 0
    rw [hR, MulOpposite.unop_op, hv]
    exact marked_elliptic_eigen ε R φ a
  have hvₖ (i : Fin 5) (a : K) :
      (MulOpposite.unop (rationalGroupEndH1 (A i) (ρ i a))).baseChange ℂ (v i) = σ i a • v i := by
    fin_cases i
    · exact hs (u 0) (algebraMap K E a)
    · exact hs (u 1) (algebraMap K E a)
    · exact hs (u 2) (algebraMap K E a)
    · exact he (u 3) a
    · exact he (u 4) a
  have hvₑ (i : Fin 5) (hi : i ∈ sixfoldPositions) (a : E) :
      (MulOpposite.unop (rationalGroupEndH1 (A i) (θ i hi a))).baseChange ℂ (v i) = τ i a • v i := by
    fin_cases i
    · exact hs (u 0) a
    · exact hs (u 1) a
    · exact hs (u 2) a
    · exact False.elim ((by decide : ¬ (3 : Fin 5) ∈ sixfoldPositions) hi)
    · exact False.elim ((by decide : ¬ (4 : Fin 5) ∈ sixfoldPositions) hi)
  have h := hD σ τ v hvₖ hvₑ
  have he : (fun i : Fin 3 => τ (i.castAdd 2)) = l := funext fun i => Fin.append_left _ _ i
  have ht : ((∀ i : Fin 4, σ i.castSucc = σ (Fin.last 4)) ∧
      Function.Injective (fun i : Fin 3 => τ (i.castAdd 2))) ↔ auxiliaryEmbeddingLabelsCompatible u := by
    rw [he]
    rfl
  by_cases hk : auxiliaryEmbeddingLabelsCompatible u
  · rw [if_pos hk]
    exact h.trans (if_pos (ht.mpr hk))
  · rw [if_neg hk]
    exact h.trans (if_neg (fun hp => hk (ht.mp hp)))

#print axioms exists_native_marked_cube_spanned_by_embedding_words

end MarkedPeriod

end

end Mumford.QuaternionHodgeStructure
