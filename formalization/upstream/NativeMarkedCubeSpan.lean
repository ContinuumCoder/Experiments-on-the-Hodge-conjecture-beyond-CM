import MumfordUpstream.NativeMarkedCubeProjector
import MumfordUpstream.NativeCubePermutationAverage
import MumfordUpstream.ComplexSpanningInvariance

/-! # Every surviving word is an oriented marked word after averaging -/

namespace Mumford.QuaternionHodgeStructure

open Module OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open WeightOne.CM EmbeddingDecomposition.CM
open Mumford.AbelianProducts Mumford.QuaternionTriple
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {E K : Type} [Field E] [NumberField E] [Algebra ℚ E]
  [Field K] [NumberField K] [Algebra ℚ K] [NumberField.IsCMField K]
  [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ]

variable {H : WeightOneHodgeStructure (E × E)} {ε : TypeHodgeStructure.CMEmbeddingType K}
  (B : CMKnownResults.CM.HodgeRealization H) (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)

private abbrev S := auxiliaryFactor B.abelianVariety R.abelianVariety
private abbrev σK : K →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ K ℂ

/-- The degree-one entries before applying the exterior projection. -/
def markedOrientedSlots (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (o : Bool) (w : Word)
    (j : Fin 5) : Complexification ((S B R j).variety.rationalCohomology 1) :=
  markedAuxiliarySlotFamily H B (fun i => orientedEmbedding τ (o,i)) ε R σK j
    (Fin.append w (fun _ : Fin 2 => if o then 0 else 1) j)

/-- The geometric exterior projection of one of the sixteen ordered
binary words in the two orientations. -/
def projectedOrientedWord (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (o : Bool) (w : Word) :=
  (nativeCubeAverage B.abelianVariety R.abelianVariety).baseChange ℂ
    (nativeH1ProductClass ℂ 4 (S B R) (markedOrientedSlots B R τ o w))

private theorem all_quadratic_labels_agree (u : ∀ j, auxiliaryEmbeddingIndex E K j)
    (hu : auxiliaryEmbeddingLabelsCompatible u) (j : Fin 5) :
    auxiliaryQuadraticLabels u j = auxiliaryQuadraticLabels u (Fin.last 4) := by
  refine Fin.lastCases ?_ ?_ j
  · rfl
  · exact hu.1

/-- A surviving tuple of basis vectors is in one of the two prescribed
orientations. After permuting the three sixfold copies its geometric
projected class is the corresponding signed ordered word. -/
theorem exists_sorted_projected_word (hK : finrank ℚ K = 2) (hE : finrank K E = 3)
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (u : ∀ j, auxiliaryEmbeddingIndex E K j)
    (hu : auxiliaryEmbeddingLabelsCompatible u) :
    ∃ (o : Bool) (w : Word) (π : Equiv.Perm (Fin 3)),
      (nativeCubeAverage B.abelianVariety R.abelianVariety).baseChange ℂ
        (nativeH1ProductClass ℂ 4 (S B R) (fun j => auxiliaryEmbeddingBasis H B ε R j (u j))) =
        π.sign • projectedOrientedWord B R τ o w := by
  let l := auxiliarySexticLabels u
  let σ := auxiliaryQuadraticLabels u (Fin.last 4)
  have hc (j : Fin 3) : (l j).comp (IsScalarTower.toAlgHom ℚ K E) = σ := by
    have h := all_quadratic_labels_agree u hu (j.castAdd 2)
    simpa only [auxiliaryQuadraticLabels, Fin.append_left, l, σ] using h
  obtain ⟨o,π,ho,hπ⟩ := exists_orientation_permutation_of_labels hK hE τ l hu.2 σ hc
  let w₀ : Word := ![(u 0).2, (u 1).2, (u 2).2]
  let w := w₀ ∘ π.symm
  let l₀ (i : Fin 3) := orientedEmbedding τ (o,i)
  let e (_ : Fin 2) : Fin 2 := if o then 0 else 1
  let v := fun j => auxiliaryEmbeddingBasis H B ε R j (u j)
  let v₀ := markedOrientedSlots B R τ o w
  have hq : quadraticOrientation o = twoEllipticEmbeddings (σK (K := K)) (e 0) := by
    cases o <;> rfl
  have h3 : u 3 = twoEllipticEmbeddings (σK (K := K)) (e 0) :=
    ((all_quadratic_labels_agree u hu (3 : Fin 5)).trans ho.symm).trans hq
  have h4 : u 4 = twoEllipticEmbeddings (σK (K := K)) (e 0) :=
    ((all_quadratic_labels_agree u hu (4 : Fin 5)).trans ho.symm).trans hq
  have hw : w ∘ π = w₀ := by
    funext i
    simp only [w, Function.comp_apply, Equiv.symm_apply_apply]
  have hl : l₀ ∘ π = l := hπ.symm
  have hv : permutedExteriorCubeSlots B R π.symm v₀ = v := by
    change permutedExteriorCubeSlots B R π.symm
      (fun j => markedAuxiliarySlotFamily H B l₀ ε R σK j (Fin.append w e j)) = v
    rw [permutedExteriorCubeSlots_marked, Equiv.symm_symm, hl, hw]
    funext j
    fin_cases j
    · exact (sixfoldEmbeddingBasis_apply H B (u 0).1 (u 0).2).symm
    · exact (sixfoldEmbeddingBasis_apply H B (u 1).1 (u 1).2).symm
    · exact (sixfoldEmbeddingBasis_apply H B (u 2).1 (u 2).2).symm
    · change markedEllipticEigenvector ε R σK (e 0) = ellipticEmbeddingBasis ε R (u 3)
      rw [h3, ellipticEmbeddingBasis_apply]
    · change markedEllipticEigenvector ε R σK (e 0) = ellipticEmbeddingBasis ε R (u 4)
      rw [h4, ellipticEmbeddingBasis_apply]
  let A := (nativeCubeAverage B.abelianVariety R.abelianVariety).baseChange ℂ
  have hh := nativeCubeAverage_permuted_word B.abelianVariety R.abelianVariety π.symm v₀
  change A (Equiv.Perm.sign π.symm • nativeH1ProductClass ℂ 4 (S B R)
    (permutedExteriorCubeSlots B R π.symm v₀)) = A (nativeH1ProductClass ℂ 4 (S B R) v₀) at hh
  rw [hv, Equiv.Perm.sign_symm, Units.smul_def, map_zsmul, ← Units.smul_def] at hh
  have ht := congrArg (π.sign • ·) hh
  have hsign : π.sign * π.sign = 1 := by
    rcases Int.units_eq_one_or π.sign with h | h <;> simp [h]
  rw [smul_smul, hsign, one_smul] at ht
  exact ⟨o,w,π,ht⟩

#print axioms exists_sorted_projected_word

private def orderedEmbeddingTuple (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (o : Bool) (w : Word)
    (j : Fin 5) : auxiliaryEmbeddingIndex E K j := by
  refine Fin.cases (orientedEmbedding τ (o,0), w 0) (fun j => ?_) j
  refine Fin.cases (orientedEmbedding τ (o,1), w 1) (fun j => ?_) j
  refine Fin.cases (orientedEmbedding τ (o,2), w 2) (fun j => ?_) j
  refine Fin.cases (quadraticOrientation o) (fun j => ?_) j
  exact Fin.cases (quadraticOrientation o) (fun j => j.elim0) j

private theorem orderedEmbeddingTuple_compatible (hK : finrank ℚ K = 2) (hE : finrank K E = 3)
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (o : Bool) (w : Word) :
    auxiliaryEmbeddingLabelsCompatible (orderedEmbeddingTuple τ o w) := by
  have hq : auxiliaryQuadraticLabels (orderedEmbeddingTuple τ o w) = fun _ => quadraticOrientation o := by
    funext j
    fin_cases j
    · exact orientedEmbedding_restrict_quadratic τ o 0
    · exact orientedEmbedding_restrict_quadratic τ o 1
    · exact orientedEmbedding_restrict_quadratic τ o 2
    · rfl
    · rfl
  have hs : auxiliarySexticLabels (orderedEmbeddingTuple τ o w) = fun j => orientedEmbedding τ (o,j) := by
    funext j
    fin_cases j <;> rfl
  constructor
  · intro j
    rw [hq]
  · rw [hs]
    intro i j he
    exact congrArg Prod.snd ((orientedEmbeddingEquiv hK hE τ).injective he)

private theorem orderedEmbeddingTuple_slots (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (o : Bool) (w : Word) :
    (fun j => auxiliaryEmbeddingBasis H B ε R j (orderedEmbeddingTuple τ o w j)) =
      markedOrientedSlots B R τ o w := by
  funext j
  fin_cases j
  · exact sixfoldEmbeddingBasis_apply H B (orientedEmbedding τ (o,0)) (w 0)
  · exact sixfoldEmbeddingBasis_apply H B (orientedEmbedding τ (o,1)) (w 1)
  · exact sixfoldEmbeddingBasis_apply H B (orientedEmbedding τ (o,2)) (w 2)
  · cases o
    · exact ellipticEmbeddingBasis_apply ε R σK 1
    · exact ellipticEmbeddingBasis_apply ε R σK 0
  · cases o
    · exact ellipticEmbeddingBasis_apply ε R σK 1
    · exact ellipticEmbeddingBasis_apply ε R σK 0

section MarkedPeriod

variable [NumberField.IsCMField E]

private abbrev markedHodge (m : MarkedPeriod E) :=
  hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem

/-- The actual normalized source is generated over the complex numbers
by the sixteen projected marked words, in the two quadratic orientations. -/
theorem exists_native_normalized_cube_spanned_by_orientations (m : MarkedPeriod E)
    (B₀ : CMKnownResults.CM.HodgeRealization (markedHodge m))
    (hK : finrank ℚ K = 2) (hE : finrank K E = 3) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (n : ℕ) (hn : 5 + n = 2 * (auxiliaryProduct B₀.abelianVariety R.abelianVariety).variety.complexDimension) :
    let P := (auxiliaryProduct B₀.abelianVariety R.abelianVariety).variety
    ∃ D : Module.End ℚ (P.rationalCohomology 5),
      ((nativeWordImage 4 (S B₀ R) D).subtype.baseChange ℂ).range =
        Submodule.span ℂ (Set.range fun ow : Bool × Word => projectedOrientedWord B₀ R τ ow.1 ow.2) := by
  obtain ⟨D,hD⟩ := exists_native_marked_cube_spanned_by_embedding_words m B₀ R n hn
  refine ⟨D,hD.trans ?_⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨u,hu⟩,rfl⟩
    obtain ⟨o,w,π,h⟩ := exists_sorted_projected_word B₀ R hK hE τ u hu
    let Q := Submodule.span ℂ (Set.range fun ow : Bool × Word => projectedOrientedWord B₀ R τ ow.1 ow.2)
    change (nativeCubeAverage B₀.abelianVariety R.abelianVariety).baseChange ℂ
      (nativeH1ProductClass ℂ 4 (S B₀ R) (fun j => auxiliaryEmbeddingBasis (markedHodge m) B₀ ε R j (u j))) ∈ Q
    rw [h, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]
    exact Q.smul_mem _ (Submodule.subset_span (Set.mem_range_self (o,w)))
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨o,w⟩,rfl⟩
    apply Submodule.subset_span
    refine ⟨⟨orderedEmbeddingTuple τ o w, orderedEmbeddingTuple_compatible hK hE τ o w⟩,?_⟩
    change (nativeCubeAverage B₀.abelianVariety R.abelianVariety).baseChange ℂ
      (nativeH1ProductClass ℂ 4 (S B₀ R) (fun j => auxiliaryEmbeddingBasis (markedHodge m) B₀ ε R j
        (orderedEmbeddingTuple τ o w j))) = projectedOrientedWord B₀ R τ o w
    rw [orderedEmbeddingTuple_slots] <;> rfl

#print axioms exists_native_normalized_cube_spanned_by_orientations

/-- It suffices to test a rational realization on the sixteen explicit
complex words. This constructs the projected rational subspace and
establishes injectivity of the realization on it. -/
theorem exists_native_normalized_cube_detected_by_words
    (m : MarkedPeriod E)
    (B₀ : CMKnownResults.CM.HodgeRealization (markedHodge m))
    (hK : finrank ℚ K = 2) (hE : finrank K E = 3) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    {U : Type*} [AddCommGroup U] [Module ℚ U]
    (n : ℕ) (hn : 5 + n = 2 * (auxiliaryProduct B₀.abelianVariety R.abelianVariety).variety.complexDimension)
    (T : (auxiliaryProduct B₀.abelianVariety R.abelianVariety).variety.rationalCohomology 5 →ₗ[ℚ] U)
    (hT : LinearIndependent ℂ (fun ow : Bool × Word =>
      T.baseChange ℂ (projectedOrientedWord B₀ R τ ow.1 ow.2))) :
    ∃ D : Module.End ℚ ((auxiliaryProduct B₀.abelianVariety R.abelianVariety).variety.rationalCohomology 5),
      ((nativeWordImage 4 (S B₀ R) D).subtype.baseChange ℂ).range =
        Submodule.span ℂ (Set.range fun ow : Bool × Word => projectedOrientedWord B₀ R τ ow.1 ow.2) ∧
      Function.Injective (T.comp (nativeWordImage 4 (S B₀ R) D).subtype) := by
  classical
  obtain ⟨D,hD⟩ := exists_native_normalized_cube_spanned_by_orientations R m B₀ hK hE τ n hn
  refine ⟨D,hD,?_⟩
  let P := (auxiliaryProduct B₀.abelianVariety R.abelianVariety).variety
  let V := nativeWordImage 4 (S B₀ R) D
  let a := fun ow : Bool × Word => projectedOrientedWord B₀ R τ ow.1 ow.2
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  let y : Complexification (P.rationalCohomology 5) := (1 : ℂ) ⊗ₜ[ℚ] V.subtype x
  have hy : y ∈ Submodule.span ℂ (Set.range a) := by
    rw [← hD]
    exact ⟨(1 : ℂ) ⊗ₜ[ℚ] x, rfl⟩
  obtain ⟨c,hc⟩ := show y ∈ (Fintype.linearCombination ℂ a).range by
    rw [Fintype.range_linearCombination]
    exact hy
  have hz : T.baseChange ℂ y = 0 := by
    change T.comp V.subtype x = 0 at hx
    change (1 : ℂ) ⊗ₜ[ℚ] (T.comp V.subtype x) = 0
    rw [hx, TensorProduct.tmul_zero]
  have hcT : Fintype.linearCombination ℂ (fun ow => T.baseChange ℂ (a ow)) c =
      Fintype.linearCombination ℂ (fun ow => T.baseChange ℂ (a ow)) 0 := by
    simp only [map_zero, Fintype.linearCombination_apply]
    rw [← hz, ← hc, Fintype.linearCombination_apply, map_sum]
    simp only [map_smul]
  have hc0 : c = 0 := (linearIndependent_iff_injective_fintypeLinearCombination.mp hT) hcT
  have hy0 : y = 0 := by rw [← hc, hc0, map_zero]
  exact Subtype.ext ((MumfordUpstream.ComplexSpanningInvariance.one_tmul_eq_zero_iff
    (V.subtype x)).mp hy0)

#print axioms exists_native_normalized_cube_detected_by_words

end MarkedPeriod

end

end Mumford.QuaternionHodgeStructure
