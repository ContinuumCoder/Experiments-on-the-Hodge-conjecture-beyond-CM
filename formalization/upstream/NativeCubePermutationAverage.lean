import MumfordUpstream.NativeCubicExteriorAlternation

/-! # The cube average on actual permuted product words -/

namespace Mumford.AbelianProducts

open CategoryTheory OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.Betti (pullback pullback_comp_eval)
open Mumford.ExteriorSquare (geometricCupComparison)
open Mumford.QuaternionHodgeStructure (nativeCubePermutationMap nativeCubeAverage)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private theorem auxiliaryCubePermutation_mul (π ρ : Equiv.Perm (Fin 3)) :
    auxiliaryCubePermutation (π * ρ) = auxiliaryCubePermutation π * auxiliaryCubePermutation ρ := by
  ext i
  refine Fin.addCases (m := 3) (n := 2) ?_ ?_ i
  · intro j
    simp [Equiv.Perm.mul_apply]
  · intro j
    simp [Equiv.Perm.mul_apply]

private theorem nativeCubePermutationMap_comp (B R : AbelianVariety) (π ρ : Equiv.Perm (Fin 3)) :
    nativeCubePermutationMap B R π ≫ nativeCubePermutationMap B R ρ =
      nativeCubePermutationMap B R (π * ρ) := by
  let A := auxiliaryFactor B R
  let p := factorProjection 4 A
  let α := auxiliaryCubePermutation
  let h (π : Equiv.Perm (Fin 3)) (i : Fin 5) := auxiliaryCubePermutation_preserves_factor B R π i
  let g := nativeCubePermutationMap B R
  have hProj (π : Equiv.Perm (Fin 3)) (i : Fin 5) : g π ≫ p i =
      p (α π i) ≫ eqToHom (congrArg AbelianVariety.toOver (h π i)) :=
    factorPermutationMap_proj 4 A (α π) (h π) i
  apply (finiteProductIsLimit 4 A).hom_ext
  rintro ⟨i⟩
  change (g π ≫ g ρ) ≫ p i = g (π * ρ) ≫ p i
  rw [Category.assoc, hProj ρ, ← Category.assoc, hProj π, Category.assoc, eqToHom_trans, hProj (π * ρ)]
  have hIndex : α (π * ρ) i = α π (α ρ i) :=
    congrArg (fun t : Equiv.Perm (Fin 5) => t i) (auxiliaryCubePermutation_mul π ρ)
  have he (j k : Fin 5) (hjk : j = k) (hj : A j = A i) (hk : A k = A i) :
      p j ≫ eqToHom (congrArg AbelianVariety.toOver hj) =
        p k ≫ eqToHom (congrArg AbelianVariety.toOver hk) := by
    subst j
    rfl
  exact he _ _ hIndex.symm ((h π (α ρ i)).trans (h ρ i)) (h (π * ρ) i)

/-- The average over actual permutations is unchanged by precomposition
with another permutation in the same block. -/
theorem nativeCubeAverage_comp_permutation (B R : AbelianVariety) (π : Equiv.Perm (Fin 3)) :
    (nativeCubeAverage B R).comp (pullback (nativeCubePermutationMap B R π) 5) =
      nativeCubeAverage B R := by
  classical
  apply LinearMap.ext
  intro x
  simp only [nativeCubeAverage, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    pullback_comp_eval, nativeCubePermutationMap_comp]
  exact Equiv.sum_comp (Equiv.mulRight π)
    (fun ρ : Equiv.Perm (Fin 3) => (1 / 6 : ℚ) • pullback (nativeCubePermutationMap B R ρ) 5 x)

/-- Every permutation fixes the image of the normalized geometric
alternator, including after extension of coefficients. -/
theorem permutation_comp_nativeCubeAverage (B R : AbelianVariety) (π : Equiv.Perm (Fin 3)) :
    (pullback (nativeCubePermutationMap B R π) 5).comp (nativeCubeAverage B R) =
      nativeCubeAverage B R := by
  classical
  apply LinearMap.ext
  intro x
  simp only [nativeCubeAverage, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul, pullback_comp_eval, nativeCubePermutationMap_comp]
  exact Equiv.sum_comp (Equiv.mulLeft π)
    (fun ρ : Equiv.Perm (Fin 3) => (1 / 6 : ℚ) • pullback (nativeCubePermutationMap B R ρ) 5 x)

/-- The two averaged Betti classes agree after applying the sign of the
permutation to the permuted ordered cup word. -/
theorem nativeCubeAverage_permuted_word (B R : AbelianVariety) (π : Equiv.Perm (Fin 3))
    (v : ∀ j : Fin 5, ℂ ⊗[ℚ] (auxiliaryFactor B R j).variety.rationalCohomology 1) :
    (nativeCubeAverage B R).baseChange ℂ (π.sign • nativeH1ProductClass ℂ 4 (auxiliaryFactor B R)
      (permutedNativeSlots ℂ 4 (auxiliaryFactor B R) (auxiliaryCubePermutation π)
        (auxiliaryCubePermutation_preserves_factor B R π) v)) =
    (nativeCubeAverage B R).baseChange ℂ (nativeH1ProductClass ℂ 4 (auxiliaryFactor B R) v) := by
  let A := auxiliaryFactor B R
  let X := finiteProduct 4 A
  let J := Albanese.HodgeComparisonIs.CM.Construction.canonicalH1 X.variety
  let C := geometricCupComparison X J rfl rfl
  have h := factorPermutationMap_pullback_word ℂ 4 A (auxiliaryCubePermutation π)
    (auxiliaryCubePermutation_preserves_factor B R π) C v
  rw [auxiliaryCubePermutation_sign] at h
  refine (congrArg ((nativeCubeAverage B R).baseChange ℂ) h.symm).trans ?_
  have h' := congrArg (LinearMap.baseChange ℂ) (nativeCubeAverage_comp_permutation B R π)
  rw [LinearMap.baseChange_comp] at h'
  exact LinearMap.congr_fun h' (nativeH1ProductClass ℂ 4 A v)

/-- On the actual coefficient words, the geometric pullback average is
the signed permutation average in the first three factors. -/
theorem nativeCubeAverage_word_eq_signed_sum (B R : AbelianVariety)
    (v : ∀ j : Fin 5, ℂ ⊗[ℚ] (auxiliaryFactor B R j).variety.rationalCohomology 1) :
    (nativeCubeAverage B R).baseChange ℂ (nativeH1ProductClass ℂ 4 (auxiliaryFactor B R) v) =
      (6 : ℂ)⁻¹ • ∑ π : Equiv.Perm (Fin 3),
        ((π.sign : ℤ) : ℂ) • nativeH1ProductClass ℂ 4 (auxiliaryFactor B R)
          (permutedNativeSlots ℂ 4 (auxiliaryFactor B R) (auxiliaryCubePermutation π)
            (auxiliaryCubePermutation_preserves_factor B R π) v) := by
  classical
  let A := auxiliaryFactor B R
  let X := (finiteProduct 4 A).variety
  let J := Albanese.HodgeComparisonIs.CM.Construction.canonicalH1 X
  let C := geometricCupComparison (finiteProduct 4 A) J rfl rfl
  let U := X.rationalCohomology 5
  let w := nativeH1ProductClass ℂ 4 A v
  let L (π : Equiv.Perm (Fin 3)) := pullback (nativeCubePermutationMap B R π) 5
  let ev : ((ℂ ⊗[ℚ] U) →ₗ[ℂ] (ℂ ⊗[ℚ] U)) →ₗ[ℚ] ℂ ⊗[ℚ] U :=
    { toFun f := f w
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let F := ev.comp (LinearMap.baseChangeHom ℚ ℂ U U)
  change F (∑ π, (1 / 6 : ℚ) • L π) = _
  rw [map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro π _
  rw [map_smul]
  have hp : F (L π) = π.sign • nativeH1ProductClass ℂ 4 A
      (permutedNativeSlots ℂ 4 A (auxiliaryCubePermutation π)
        (auxiliaryCubePermutation_preserves_factor B R π) v) := by
    change (pullback (nativeCubePermutationMap B R π) 5).baseChange ℂ w = _
    exact (factorPermutationMap_pullback_word ℂ 4 A (auxiliaryCubePermutation π)
      (auxiliaryCubePermutation_preserves_factor B R π) C v).trans
        (by rw [auxiliaryCubePermutation_sign])
  rw [hp,Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]
  rw [← IsScalarTower.algebraMap_smul ℂ (1 / 6 : ℚ)]
  norm_num <;> rfl

#print axioms nativeCubeAverage_permuted_word
#print axioms nativeCubeAverage_word_eq_signed_sum

end

end Mumford.AbelianProducts
