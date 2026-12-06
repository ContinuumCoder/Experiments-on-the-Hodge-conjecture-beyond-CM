import MumfordUpstream.NativeSlotCoefficientNormalization
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Rational multilinear comparisons on the actual product cohomology -/

namespace Mumford.AbelianProducts

open Module OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.Betti (pullback)
open Mumford.GeometricCorrespondences (orderedDegreeOneCup)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-- A multilinear comparison of the degree-one factors that is rational
on rational words comes from a rational linear map on the actual product
cohomology. This uses independence of the genuine Künneth words. -/
theorem exists_rational_map_on_native_product_words
    (K : Type*) [Field K] [Algebra ℚ K]
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (n : ℕ) (A : Fin (n + 1) → AbelianVariety)
    (N : MultilinearMap (by first | exact RingHom.id K | exact K) (fun j => K ⊗[ℚ] (A j).variety.rationalCohomology 1) (K ⊗[ℚ] V))
    (a : (∀ j, (A j).variety.rationalCohomology 1) → V)
    (ha : ∀ w, N (fun j => (1 : K) ⊗ₜ[ℚ] w j) = (1 : K) ⊗ₜ[ℚ] a w) :
    ∃ f : (finiteProduct n A).variety.rationalCohomology (n + 1) →ₗ[ℚ] V,
      ∀ w, (f.baseChange K) (nativeH1ProductClass K n A w) = N w := by
  let X := (finiteProduct n A).variety
  let I (j : Fin (n+1)) : Type := ↥(Basis.ofVectorSpaceIndex ℚ ((A j).variety.rationalCohomology 1))
  let B (j : Fin (n+1)) := Basis.ofVectorSpace ℚ ((A j).variety.rationalCohomology 1)
  let w (i : ∀ j, I j) : ∀ j, (A j).variety.rationalCohomology 1 := fun j => B j (i j)
  let c (i : ∀ j, I j) : X.rationalCohomology (n+1) :=
    orderedDegreeOneCup X (n+1) (fun j => pullback (factorProjection n A j) 1 (w i j))
  have h : LinearIndependent ℚ (fun i : ∀ j, I j => (1 : ℚ) ⊗ₜ[ℚ] c i) := by
    have hB (j : Fin (n+1)) : LinearIndependent ℚ (fun i : I j => (1 : ℚ) ⊗ₜ[ℚ] (B j i)) := by
      have he : (fun i : I j => (1 : ℚ) ⊗ₜ[ℚ] (B j i)) = (B j).baseChange ℚ :=
        funext fun i => (Basis.baseChange_apply ℚ (B j) i).symm
      rw [he]
      exact ((B j).baseChange ℚ).linearIndependent
    have hi := nativeH1ProductClass_linearIndependent ℚ n A I (fun j b => (1 : ℚ) ⊗ₜ[ℚ] (B j b)) hB
    convert hi using 1
    funext i
    exact (nativeH1ProductClass_on_rational ℚ n A (w i)).symm
  have hc : LinearIndependent ℚ c := LinearIndependent.of_comp (TensorProduct.mk ℚ ℚ _ 1) h
  let P := Finsupp.linearCombination ℚ c
  obtain ⟨R,hR⟩ := P.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hc.finsuppLinearCombination_injective)
  let f := (Finsupp.linearCombination ℚ (fun i => a (w i))).comp R
  have hf (i : ∀ j, I j) : f (c i) = a (w i) := by
    have hi := LinearMap.congr_fun hR (Finsupp.single i 1)
    simp only [LinearMap.comp_apply, P, Finsupp.linearCombination_single, one_smul, LinearMap.id_apply] at hi
    simp only [f,LinearMap.comp_apply,hi,Finsupp.linearCombination_single,one_smul]
  refine ⟨f, ?_⟩
  let Ω := (coefficientOrderedSlotCup K X (n+1)).compLinearMap
    (fun j => (pullback (factorProjection n A j) 1).baseChange K)
  have hΩ (v : ∀ j, K ⊗[ℚ] (A j).variety.rationalCohomology 1) : Ω v = nativeH1ProductClass K n A v := by
    rw [nativeH1ProductClass_eq_coefficientOrderedSlotCup]
    rfl
  have he : (f.baseChange K).compMultilinearMap Ω = N := by
    apply Basis.ext_multilinear (fun j => (B j).baseChange K)
    intro i
    simp only [Basis.baseChange_apply, LinearMap.compMultilinearMap_apply, hΩ,
      nativeH1ProductClass_on_rational, LinearMap.baseChange_tmul]
    change (1 : K) ⊗ₜ[ℚ] f (c i) = N (fun j => (1 : K) ⊗ₜ[ℚ] w i j)
    rw [hf, ha]
  intro v
  rw [← hΩ v]
  exact DFunLike.congr_fun he v

#print axioms exists_rational_map_on_native_product_words

end

end Mumford.AbelianProducts
