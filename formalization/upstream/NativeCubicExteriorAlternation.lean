import MumfordUpstream.NativeCubicExteriorComparison

/-! # The native cubic comparison factors through the permutation average -/

namespace Mumford.QuaternionHodgeStructure

open Module OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open WeightOne.CM Mumford.AbelianProducts Mumford.QuaternionSector Mumford.QuaternionTriple
open Mumford.Betti (pullback)
open Mumford.ExteriorSquare (geometricCupComparison)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

variable {E K : Type} [Field E] [NumberField E] [Algebra ℚ E]
  [Field K] [NumberField K] [Algebra ℚ K] [NumberField.IsCMField K]
  [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ]

variable {H : WeightOneHodgeStructure (E × E)} {ε : TypeHodgeStructure.CMEmbeddingType K}
  (B : CMKnownResults.CM.HodgeRealization H) (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)

private abbrev A := auxiliaryFactor B.abelianVariety R.abelianVariety
private abbrev P := auxiliaryProduct B.abelianVariety R.abelianVariety
private abbrev slot (j : Fin 5) := Complexification ((A B R j).variety.rationalCohomology 1)

/-- The actual geometric factor permutation of the three copies of the
auxiliary sixfold, fixing both elliptic factors. -/
def nativeCubePermutationMap (B R : AbelianVariety) (π : Equiv.Perm (Fin 3)) :
    (auxiliaryProduct B R).toOver ⟶ (auxiliaryProduct B R).toOver :=
  factorPermutationMap 4 (auxiliaryFactor B R) (auxiliaryCubePermutation π)
    (auxiliaryCubePermutation_preserves_factor B R π)

/-- The rational pullback average realizing the exterior cube. -/
def nativeCubeAverage (B R : AbelianVariety) :
    (auxiliaryProduct B R).variety.rationalCohomology 5 →ₗ[ℚ]
      (auxiliaryProduct B R).variety.rationalCohomology 5 :=
  ∑ π : Equiv.Perm (Fin 3), (1 / 6 : ℚ) • pullback (nativeCubePermutationMap B R π) 5

theorem exteriorComparisonCoordinates_permuted (a : Basis (Fin 3) K E)
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (b : Fin 3 → ℂ) (n : ℂ)
    (π : Equiv.Perm (Fin 3)) (v : ∀ j, slot B R j) :
    exteriorComparisonCoordinates B R a τ b n (permutedExteriorCubeSlots B R π v) =
      π.sign • exteriorComparisonCoordinates B R a τ b n v := by
  funext w
  simp only [exteriorComparisonCoordinates, MultilinearMap.pi_apply, _root_.add_apply,
    _root_.smul_apply, splitExteriorWord_permuted, Pi.smul_apply]
  rw [smul_add, smul_comm π.sign, smul_comm π.sign]

private theorem baseChange_uniformAverage {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℚ V] [Module ℚ W] {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = 6)
    (f : V →ₗ[ℚ] W) (P : ι → Module.End ℚ V) (u : ℂ ⊗[ℚ] V)
    (h : ∀ i, f.baseChange ℂ ((P i).baseChange ℂ u) = f.baseChange ℂ u) :
    f.baseChange ℂ ((∑ i, (1 / 6 : ℚ) • P i : Module.End ℚ V).baseChange ℂ u) =
      f.baseChange ℂ u := by
  classical
  let L := (f.baseChange ℂ).restrictScalars ℚ
  let ev : ((ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] V)) →ₗ[ℚ] ℂ ⊗[ℚ] V := {
    toFun S := S u
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  let T := L.comp (ev.comp (LinearMap.baseChangeHom ℚ ℂ V V))
  change T (∑ i, (1 / 6 : ℚ) • P i) = f.baseChange ℂ u
  have hT (i : ι) : T (P i) = f.baseChange ℂ u := h i
  rw [map_sum]
  simp only [map_smul, hT, Finset.sum_const, Finset.card_univ, hcard]
  norm_num [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]

/-- On actual native five-factor Betti words the geometric
antisymmetrization leaves the normalized exterior comparison unchanged. -/
theorem exteriorComparison_nativeCubeAverage {T : AbelianVariety}
    (d : Basis Word ℂ (Complexification (T.variety.rationalCohomology 1)))
    (a : Basis (Fin 3) K E) (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (b : Fin 3 → ℂ) (n : ℂ)
    (f : (P B R).variety.rationalCohomology 5 →ₗ[ℚ] T.variety.rationalCohomology 1)
    (hf : ∀ v : ∀ j, slot B R j, d.equivFun ((f.baseChange ℂ)
      (nativeH1ProductClass ℂ 4 (A B R) v)) = exteriorComparisonCoordinates B R a τ b n v)
    (v : ∀ j, slot B R j) :
    f.baseChange ℂ ((nativeCubeAverage B.abelianVariety R.abelianVariety).baseChange ℂ
      (nativeH1ProductClass ℂ 4 (A B R) v)) =
        f.baseChange ℂ (nativeH1ProductClass ℂ 4 (A B R) v) := by
  classical
  let C₀ := (finiteProduct 4 (A B R))
  let J := Albanese.HodgeComparisonIs.CM.Construction.canonicalH1 C₀.variety
  let C := geometricCupComparison C₀ J rfl rfl
  let k := f.baseChange ℂ
  let w := nativeH1ProductClass ℂ 4 (A B R) v
  have he (π : Equiv.Perm (Fin 3)) :
      k ((pullback (nativeCubePermutationMap B.abelianVariety R.abelianVariety π) 5).baseChange ℂ w) = k w := by
    apply d.equivFun.injective
    change d.equivFun (k ((pullback (nativeCubePermutationMap B.abelianVariety R.abelianVariety π)
      5).baseChange ℂ w)) = _
    rw [show (pullback (nativeCubePermutationMap B.abelianVariety R.abelianVariety π) 5).baseChange ℂ w =
      π.sign • nativeH1ProductClass ℂ 4 (A B R) (permutedExteriorCubeSlots B R π v) from
      (factorPermutationMap_pullback_word ℂ 4 (A B R) (auxiliaryCubePermutation π)
        (auxiliaryCubePermutation_preserves_factor B.abelianVariety R.abelianVariety π) C v).trans
          (by rw [auxiliaryCubePermutation_sign])]
    simp only [Units.smul_def, map_zsmul, k, w, hf]
    rw [exteriorComparisonCoordinates_permuted, ← Units.smul_def, smul_smul]
    have hsign : π.sign * π.sign = 1 := by
      rcases Int.units_eq_one_or π.sign with h | h <;> simp [h]
    rw [hsign, one_smul]
  have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    norm_num [Fintype.card_perm, Nat.factorial]
  exact baseChange_uniformAverage hcard f (fun π =>
    pullback (nativeCubePermutationMap B.abelianVariety R.abelianVariety π) 5) w he

#print axioms exteriorComparison_nativeCubeAverage

end

end Mumford.QuaternionHodgeStructure
