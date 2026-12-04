import MumfordUpstream.PeriodEdgeDifference
import OAI.AlgebraicTopology.Cohomology.Singular.CubicalTriangulationComparison

/-! A weighted star in a contractible branch disk may be replaced by
paths with a different common starting point. The balancing relation
on the weights cancels the change at the common starting point. -/

namespace MumfordUpstream

open CategoryTheory
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- On a genuine disk, replacing the weighted radial star by weighted
arcs on a small circle changes its singular chain by a boundary,
provided the weights are balanced and the outer endpoints agree. -/
theorem branchStarReplacement_boundary
    {K : Type} [Field K] (X : TopCat) [ContractibleSpace X]
    {ι : Type} (I : Finset ι) (a c : ι → (TopCat.I ⟶ X)) (w : ι → K)
    (x y : X) (ha : ∀ i ∈ I, a i 0 = x) (hc : ∀ i ∈ I, c i 0 = y)
    (h₁ : ∀ i ∈ I, a i 1 = c i 1) (hw : ∑ i ∈ I, w i = 0) :
    ∃ z : (Evaluation.singularScalarChains (R := K) X).X 2,
      (Evaluation.singularScalarChains (R := K) X).d 2 1 z =
      (∑ i ∈ I, w i • periodEdge (R := K) (a i)) -
      (∑ i ∈ I, w i • periodEdge (R := K) (c i)) := by
  let C := Evaluation.singularScalarChains (R := K) X
  let A := ∑ i ∈ I, w i • periodEdge (R := K) (a i)
  let B := ∑ i ∈ I, w i • periodEdge (R := K) (c i)
  have hBoundary : C.d 1 0 (A-B) = 0 := by
    let P (z : X) := ChainDual.simplexChain (R := K) (TopCat.toSSet.obj X) (TopCat.toSSetObj₀Equiv.symm z)
    have haBoundary : C.d 1 0 A = ∑ i ∈ I, w i • P (a i 1) := by
      dsimp only [A]
      rw [map_sum]
      calc
        _ = ∑ i ∈ I, (w i • P (a i 1) - w i • P x) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [map_smul,periodEdge_boundary,ha i hi,smul_sub]
        _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hw, zero_smul, sub_zero]
    have hcBoundary : C.d 1 0 B = ∑ i ∈ I, w i • P (c i 1) := by
      dsimp only [B]
      rw [map_sum]
      calc
        _ = ∑ i ∈ I, (w i • P (c i 1) - w i • P y) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [map_smul,periodEdge_boundary,hc i hi,smul_sub]
        _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hw, zero_smul, sub_zero]
    rw [map_sub,haBoundary,hcBoundary]
    apply sub_eq_zero.mpr (Finset.sum_congr rfl ?_)
    intro i hi
    rw [h₁ i hi]
  let z : ChainRepresentatives.chainCycles C 1 :=
    ⟨A-B, (ChainRepresentatives.mem_chainCycles_iff_succ C 0 _).mpr hBoundary⟩
  have h0 : Limits.IsZero (C.homology 1) :=
    CubicalTriangulationComparison.isZero_continuousSingularHomology_of_contractible (ModuleCat.of K K) X 1 (by decide)
  have : Subsingleton (C.homology 1) := ModuleCat.subsingleton_of_isZero h0
  exact (ChainRepresentatives.chainClass_eq_zero_iff_exists C 1 z).mp (Subsingleton.elim _ _)

#print axioms branchStarReplacement_boundary

end

end MumfordUpstream
