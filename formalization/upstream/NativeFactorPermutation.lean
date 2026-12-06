import MumfordUpstream.NativeSlotHodgeType
import MumfordUpstream.NativeFactorwisePullback

/-! # Permuting factors of a geometric Künneth word -/

namespace Mumford.AbelianProducts

open CategoryTheory Module OAI.AlgebraicGeometry
open CategoryTheory.Limits (Fan)
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.ExteriorSquare (CupComparison HodgeOne)
open Mumford.Betti (pullback pullback_comp_eval)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1250000

variable (K : Type*) [Field K] [Algebra ℚ K]

/-- After scalar extension, the actual ordered cup of first cohomology
changes by the sign of a reordering of its arguments. -/
theorem coefficientOrderedSlotCup_permutation {A : AbelianVariety} {H : HodgeOne A}
    (C : CupComparison A H) (r : ℕ) (v : Fin r → K ⊗[ℚ] A.variety.rationalCohomology 1)
    (π : Equiv.Perm (Fin r)) :
    coefficientOrderedSlotCup K A.variety r (v ∘ π) =
      π.sign • coefficientOrderedSlotCup K A.variety r v := by
  let : FiniteDimensional ℚ (A.variety.rationalCohomology 1) := H.finiteDimensional
  have hPerm := (exteriorPower.ιMulti K r).map_perm v π
  rw [coefficientOrderedSlotCup_eq_exterior K C, coefficientOrderedSlotCup_eq_exterior K C,
    hPerm, Units.smul_def, map_zsmul, map_zsmul] <;> rfl

/-- The native scheme map permuting factors within blocks of identical
abelian varieties. -/
def factorPermutationMap (m : ℕ) (A : Fin (m + 1) → AbelianVariety)
    (π : Equiv.Perm (Fin (m + 1))) (hA : ∀ i, A (π i) = A i) :
    (finiteProduct m A).toOver ⟶ (finiteProduct m A).toOver :=
  (finiteProductIsLimit m A).lift (Fan.mk _ fun i =>
    factorProjection m A (π i) ≫ eqToHom (congrArg AbelianVariety.toOver (hA i)))

theorem factorPermutationMap_proj (m : ℕ) (A : Fin (m + 1) → AbelianVariety)
    (π : Equiv.Perm (Fin (m + 1))) (hA : ∀ i, A (π i) = A i) (i : Fin (m + 1)) :
    factorPermutationMap m A π hA ≫ factorProjection m A i =
      factorProjection m A (π i) ≫ eqToHom (congrArg AbelianVariety.toOver (hA i)) :=
  (finiteProductIsLimit m A).fac _ (Discrete.mk i)

private def factorH1Reindex {B C : AbelianVariety} (h : B = C) :
    (K ⊗[ℚ] C.variety.rationalCohomology 1) ≃
      (K ⊗[ℚ] B.variety.rationalCohomology 1) :=
  Equiv.cast (congrArg (fun A : AbelianVariety => K ⊗[ℚ] A.variety.rationalCohomology 1) h.symm)

/-- Transport the original class in the factor of index `π.symm j` to the
equal abelian variety in the new factor of index `j`. -/
def permutedNativeSlots (m : ℕ) (A : Fin (m + 1) → AbelianVariety)
    (π : Equiv.Perm (Fin (m + 1))) (hA : ∀ i, A (π i) = A i)
    (v : ∀ i, K ⊗[ℚ] (A i).variety.rationalCohomology 1)
    (j : Fin (m + 1)) : K ⊗[ℚ] (A j).variety.rationalCohomology 1 :=
  π.piCongr (W := fun i => K ⊗[ℚ] (A i).variety.rationalCohomology 1)
    (Z := fun i => K ⊗[ℚ] (A i).variety.rationalCohomology 1) (fun i => factorH1Reindex K (hA i)) v j

private theorem factorH1Reindex_apply {B C : AbelianVariety} (h : B = C)
    (v : K ⊗[ℚ] C.variety.rationalCohomology 1) :
    factorH1Reindex K h v =
      (pullback (eqToHom (congrArg AbelianVariety.toOver h)) 1).baseChange K v := by
  subst C
  change v = (pullback (𝟙 B.toOver) 1).baseChange K v
  have h : pullback (𝟙 B.toOver) 1 = LinearMap.id := by
    change (OAI.AlgebraicTopology.Cohomology.Singular.Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ)
      (Mumford.Betti.pointsMap (𝟙 B.toOver)) 1).hom = _
    rw [show Mumford.Betti.pointsMap (𝟙 B.toOver) = 𝟙 (TopCat.of B.variety.analyticSpace) from
      CategoryTheory.Functor.map_id _ _, OAI.AlgebraicTopology.Cohomology.Singular.Functor.singularCohomologyPullback_id]
    rfl
  rw [h, LinearMap.baseChange_id, LinearMap.id_apply]

private theorem permutedNativeSlots_apply (m : ℕ) (A : Fin (m + 1) → AbelianVariety)
    (π : Equiv.Perm (Fin (m + 1))) (hA : ∀ i, A (π i) = A i)
    (v : ∀ i, K ⊗[ℚ] (A i).variety.rationalCohomology 1) (i : Fin (m + 1)) :
    permutedNativeSlots K m A π hA v (π i) =
      (pullback (eqToHom (congrArg AbelianVariety.toOver (hA i))) 1).baseChange K (v i) := by
  rw [permutedNativeSlots, Equiv.piCongr_apply_apply, factorH1Reindex_apply]

/-- Pullback under an actual blockwise factor permutation on the product
gives the tensor word with permuted slots and the exterior sign. -/
theorem factorPermutationMap_pullback_word (m : ℕ) (A : Fin (m + 1) → AbelianVariety)
    (π : Equiv.Perm (Fin (m + 1))) (hA : ∀ i, A (π i) = A i)
    {J : HodgeOne (finiteProduct m A)} (C : CupComparison (finiteProduct m A) J)
    (v : ∀ i, K ⊗[ℚ] (A i).variety.rationalCohomology 1) :
    (pullback (factorPermutationMap m A π hA) (m + 1)).baseChange K
        (nativeH1ProductClass K m A v) =
      π.sign • nativeH1ProductClass K m A (permutedNativeSlots K m A π hA v) := by
  rw [nativeH1ProductClass_eq_coefficientOrderedSlotCup, coefficientOrderedSlotCup_pullback,
    nativeH1ProductClass_eq_coefficientOrderedSlotCup]
  let w (j : Fin (m + 1)) :=
    (pullback (factorProjection m A j) 1).baseChange K (permutedNativeSlots K m A π hA v j)
  have hw : (fun i => (pullback (factorPermutationMap m A π hA) 1).baseChange K
      ((pullback (factorProjection m A i) 1).baseChange K (v i))) = w ∘ π := by
    funext i
    change _ = (pullback (factorProjection m A (π i)) 1).baseChange K
      (permutedNativeSlots K m A π hA v (π i))
    rw [permutedNativeSlots_apply]
    have hf :
        (pullback (factorPermutationMap m A π hA) 1).comp (pullback (factorProjection m A i) 1) =
          (pullback (factorProjection m A (π i)) 1).comp
            (pullback (eqToHom (congrArg AbelianVariety.toOver (hA i))) 1) := by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, pullback_comp_eval, factorPermutationMap_proj]
    have hb := congrArg (LinearMap.baseChange K) hf
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hb
    exact DFunLike.congr_fun hb (v i)
  rw [hw, coefficientOrderedSlotCup_permutation K C]

#print axioms factorPermutationMap_pullback_word

end

end Mumford.AbelianProducts
