import MumfordUpstream.BranchStarReplacement

/-! An exact chain-level circular replacement of the projected rays. -/

namespace MumfordUpstream

open CategoryTheory OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- In a contractible branch disk, cut the spokes at the circle and
insert the consecutive arcs. The coefficient of an arc leaving a
spoke of weight w is a/(1-a) times w, where advancing one spoke
multiplies the ray weight by a. The identity is a boundary of
actual singular chains. -/
theorem branchCyclicArcReplacement_boundary
    {K : Type} [Field K] (X : TopCat) [ContractibleSpace X]
    {ι : Type} [Fintype ι] (next : Equiv.Perm ι)
    (a : K) (ha : a ≠ 1)
    (w : ι → K) (hAdvance : ∀ i, w (next i) = a * w i)
    (ray stem arc : ι → (TopCat.I ⟶ X)) (x : X) (tip : ι → X)
    (hRay : ∀ i, ray i 0 = x) (hStem : ∀ i, stem i 0 = tip i)
    (hOuter : ∀ i, stem i 1 = ray i 1)
    (hArc₀ : ∀ i, arc i 0 = tip i) (hArc₁ : ∀ i, arc i 1 = tip (next i)) :
    ∃ z : (Evaluation.singularScalarChains (R := K) X).X 2,
      (Evaluation.singularScalarChains (R := K) X).d 2 1 z =
        (∑ i, w i • periodEdge (R := K) (ray i)) -
          ((∑ i, w i • periodEdge (R := K) (stem i)) +
            ∑ i, (a / (1 - a) * w i) • periodEdge (R := K) (arc i)) := by
  classical
  let C := Evaluation.singularScalarChains (R := K) X
  let P (y : X) := ChainDual.simplexChain (R := K) (TopCat.toSSet.obj X)
    (TopCat.toSSetObj₀Equiv.symm y)
  have hEdge (f : TopCat.I ⟶ X) :
      C.d 1 0 (periodEdge (R := K) f) = P (f 1) - P (f 0) := periodEdge_boundary f
  let β (i : ι) := a / (1 - a) * w i
  have hβ (i : ι) : β (next.symm i) - β i = w i := by
    have hh := hAdvance (next.symm i)
    rw [next.apply_symm_apply] at hh
    dsimp only [β]
    field_simp [sub_ne_zero.mpr (Ne.symm ha)]
    linear_combination hh.symm
  have hsum : (∑ i, w i) = 0 := by
    have hShift := Equiv.sum_comp next.symm β
    simp_rw [← hβ,Finset.sum_sub_distrib,hShift,sub_self]
  let Ray := ∑ i, w i • periodEdge (R := K) (ray i)
  let Stem := ∑ i, w i • periodEdge (R := K) (stem i)
  let Arc := ∑ i, β i • periodEdge (R := K) (arc i)
  have hA : C.d 1 0 Ray = ∑ i, w i • P (ray i 1) := by
    dsimp only [Ray]
    calc
      _ = ∑ i, w i • (P (ray i 1) - P x) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,hEdge,hRay]
      _ = _ := by
        simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hsum,zero_smul,sub_zero]
  have hS : C.d 1 0 Stem = (∑ i, w i • P (ray i 1)) - ∑ i, w i • P (tip i) := by
    dsimp only [Stem]
    calc
      _ = ∑ i, w i • (P (ray i 1) - P (tip i)) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,hEdge,hStem,hOuter]
      _ = _ := by simp only [smul_sub,Finset.sum_sub_distrib]
  have hArcShift : (∑ i, β i • P (tip (next i))) = ∑ i, β (next.symm i) • P (tip i) := by
    simpa only [Equiv.symm_apply_apply, Function.comp_apply] using
      (Equiv.sum_comp next (fun i => β (next.symm i) • P (tip i)))
  have hB : C.d 1 0 Arc = ∑ i, w i • P (tip i) := by
    dsimp only [Arc]
    calc
      _ = ∑ i, β i • (P (tip (next i)) - P (tip i)) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,hEdge,hArc₀,hArc₁]
      _ = _ := by
        simp only [smul_sub,Finset.sum_sub_distrib]
        rw [hArcShift,← Finset.sum_sub_distrib]
        simp only [← sub_smul,hβ]
  have hCycle : C.d 1 0 (Ray - (Stem + Arc)) = 0 := by
    rw [map_sub,map_add,hA,hS,hB,sub_add_cancel,sub_self]
  let q : ChainRepresentatives.chainCycles C 1 :=
    ⟨Ray - (Stem + Arc), (ChainRepresentatives.mem_chainCycles_iff_succ C 0 _).mpr hCycle⟩
  have hz : Limits.IsZero (C.homology 1) :=
    CubicalTriangulationComparison.isZero_continuousSingularHomology_of_contractible
      (ModuleCat.of K K) X 1 (by decide)
  let : Subsingleton (C.homology 1) := ModuleCat.subsingleton_of_isZero hz
  exact (ChainRepresentatives.chainClass_eq_zero_iff_exists C 1 q).mp (Subsingleton.elim _ _)

#print axioms branchCyclicArcReplacement_boundary

end

end MumfordUpstream
