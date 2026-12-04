import MumfordUpstream.NativeGraphPullback
import MumfordUpstream.NativeFactorwisePullback
import MumfordUpstream.RationalAbelianActions

/-! # Rational factorwise endomorphisms on genuine auxiliary Betti words -/

namespace Mumford.AbelianProducts

open CategoryTheory OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open Mumford.GeometricCorrespondences Mumford.Betti
open scoped TensorProduct nonZeroDivisors

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

private theorem rationalGroupEndH1_eq_smul_pullback (A : AbelianVariety) (a : RationalGroupEnd A) :
    ∃ (c : ℚ) (g : A.toOver ⟶ A.toOver),
      MulOpposite.unop (rationalGroupEndH1 A a) = c • pullback g 1 := by
  obtain ⟨⟨f, t⟩, h⟩ := IsLocalizedModule.surj ℤ⁰ (TensorProduct.mk ℤ ℚ (GroupEnd A) 1) a
  change (t : ℤ) • a = 1 ⊗ₜ[ℤ] f at h
  let g := GroupEndomorphismRing.GroupEndomorphism.toHom A.toOver f
  have hh := congrArg (fun x => MulOpposite.unop (rationalGroupEndH1 A x)) h
  rw [map_zsmul, rationalGroupEndH1_tmul, one_smul, ← Int.cast_smul_eq_zsmul ℚ] at hh
  change ((t : ℤ) : ℚ) • MulOpposite.unop (rationalGroupEndH1 A a) = pullback g 1 at hh
  have ht : ((t : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero t.property)
  exact ⟨((t : ℤ) : ℚ)⁻¹, g, by rw [← hh, inv_smul_smul₀ ht]⟩

variable (K : Type*) [Field K] [Algebra ℚ K]

/-- Scaling the individual geometric Künneth factors scales their word by
the product of the scalars. -/
theorem nativeH1ProductClass_smul (m : ℕ) (A : Fin (m + 1) → AbelianVariety)
    (c : Fin (m + 1) → K) (v : ∀ i, K ⊗[ℚ] (A i).variety.rationalCohomology 1) :
    nativeH1ProductClass K m A (fun i => c i • v i) =
      (∏ i, c i) • nativeH1ProductClass K m A v := by
  rw [nativeH1ProductClass_eq_coefficientOrderedSlotCup, nativeH1ProductClass_eq_coefficientOrderedSlotCup]
  simp only [map_smul]
  exact (coefficientOrderedSlotCup K (finiteProduct m A).variety (m + 1)).map_smul_univ c
    (fun i => (pullback (factorProjection m A i) 1).baseChange K (v i))

/-- A rational endomorphism on each individual abelian factor gives one
genuine rational cycle whose action has the prescribed tensor product
action on the middle Künneth component. -/
theorem exists_factorwise_rational_cycle (m : ℕ) (A : Fin (m + 1) → AbelianVariety)
    (a : ∀ i, RationalGroupEnd (A i)) (n : ℕ)
    (h : m + 1 + n = 2 * (finiteProduct m A).variety.complexDimension) :
    let X := (finiteProduct m A).variety
    ∃ z : RationalDimensionCycle (nativeProduct X X) X.complexDimension,
      ∀ (K : Type*) [Field K] [Algebra ℚ K] (v : ∀ i, K ⊗[ℚ] (A i).variety.rationalCohomology 1),
        (rationalGradedCycleAction (nativeProductFst X X) (nativeProductSnd X X) X.complexDimension
          (m + 1) (m + 1) n (by
            have h' : m + 1 + n = 2 * X.complexDimension := h
            rw [nativeProduct_dim]
            omega) h z).baseChange K
            (nativeH1ProductClass K m A v) =
          nativeH1ProductClass K m A (fun i =>
            (MulOpposite.unop (rationalGroupEndH1 (A i) (a i))).baseChange K (v i)) := by
  let X := (finiteProduct m A).variety
  choose c g hg using fun i => rationalGroupEndH1_eq_smul_pullback (A i) (a i)
  let F := factorwiseProductMap m A A g
  obtain ⟨z, hz⟩ := exists_graph_cycle_pullback F (m + 1) n h
  have hX : m + 1 + n = 2 * X.complexDimension := h
  let Z := fun w => rationalGradedCycleAction (nativeProductFst X X) (nativeProductSnd X X) X.complexDimension
    (m + 1) (m + 1) n (by rw [nativeProduct_dim]; omega) hX w
  let t : ℚ := ∏ i, c i
  refine ⟨t • z, ?_⟩
  intro K _ _ v
  have hZ : Z (t • z) = t • Z z := LinearMap.ext fun u =>
    rationalGradedCycleAction_smul _ _ _ _ _ _ _ _ z t u
  have hz' : Z z = pullback F (m + 1) := hz
  change (Z (t • z)).baseChange K _ = _
  rw [hZ, hz', LinearMap.baseChange_smul, LinearMap.smul_apply, factorwiseProductMap_pullback_word]
  have hg' (i : Fin (m + 1)) :
      (MulOpposite.unop (rationalGroupEndH1 (A i) (a i))).baseChange K (v i) =
        algebraMap ℚ K (c i) • (pullback (g i) 1).baseChange K (v i) := by
    rw [hg, LinearMap.baseChange_smul, LinearMap.smul_apply, IsScalarTower.algebraMap_smul]
  simp only [hg']
  rw [nativeH1ProductClass_smul, ← map_prod, IsScalarTower.algebraMap_smul]

#print axioms exists_factorwise_rational_cycle

end

end Mumford.AbelianProducts
