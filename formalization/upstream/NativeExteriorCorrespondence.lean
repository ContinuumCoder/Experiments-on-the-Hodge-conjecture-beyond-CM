import MumfordUpstream.NativeFactorPermutation
import MumfordUpstream.NativeRationalLabelProjector

/-! # Antisymmetrization by actual factor graphs -/

namespace Mumford.AbelianProducts

open Module OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open Mumford.Betti (pullback exists_graph_cycle_pullback)
open Mumford.ExteriorSquare (HodgeOne CupComparison)
open Mumford.GeometricCorrespondences
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

open Classical in
/-- A rational combination of factor graphs acts on the genuine geometric
words by the signed combination of the corresponding permutations.
The ordinary permutation average realizes the antisymmetrization of the
tensor factors in the indicated block of degree-one classes. -/
theorem exists_exterior_permutation_cycle (m : ℕ) (A : Fin (m + 1) → AbelianVariety)
    {I : Type*} [Fintype I] (π : I → Equiv.Perm (Fin (m + 1))) (c : I → ℚ)
    (hA : ∀ k i, A (π k i) = A i)
    {J : HodgeOne (finiteProduct m A)} (C : CupComparison (finiteProduct m A) J)
    (n : ℕ) (hn : m + 1 + n = 2 * (finiteProduct m A).variety.complexDimension) :
    let X := (finiteProduct m A).variety
    ∃ z : RationalDimensionCycle (nativeProduct X X) X.complexDimension,
      ∀ (K : Type*) [Field K] [Algebra ℚ K] (v : ∀ i, K ⊗[ℚ] (A i).variety.rationalCohomology 1),
        (endocycleActionLinear X (m + 1) n hn z).baseChange K (nativeH1ProductClass K m A v) =
          ∑ k, c k • (π k).sign • nativeH1ProductClass K m A (permutedNativeSlots K m A (π k) (hA k) v) := by
  let X := (finiteProduct m A).variety
  let Xk (k : I) := factorPermutationMap m A (π k) (hA k)
  choose z hz using fun k => exists_graph_cycle_pullback (Xk k) (m + 1) n hn
  refine ⟨∑ k, c k • z k, ?_⟩
  intro K _ _ v
  let Q := (LinearMap.baseChangeHom ℚ K (X.rationalCohomology (m + 1)) (X.rationalCohomology (m + 1))).comp
    (endocycleActionLinear X (m + 1) n hn)
  change Q (∑ k, c k • z k) (nativeH1ProductClass K m A v) = _
  rw [map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, LinearMap.smul_apply]
  have h : endocycleActionLinear X (m + 1) n hn (z k) = pullback (Xk k) (m + 1) := hz k
  change c k • ((endocycleActionLinear X (m + 1) n hn (z k)).baseChange K
    (nativeH1ProductClass K m A v)) = _
  rw [h, factorPermutationMap_pullback_word K m A (π k) (hA k) C]

#print axioms exists_exterior_permutation_cycle

end

end Mumford.AbelianProducts
