import Mumford.CubicToricWeights
import Mathlib.Tactic.LinearCombination

/-! The arithmetic certificates carry geometric meaning over the reals.
Each pair of displayed cones meets in the cone on their common rays. -/

namespace Mumford.Cubic.Toric

open Set

noncomputable section
set_option maxHeartbeats 4500000

abbrev WeightVector := Fin 5 → ℝ

def linearCombination (B : Fin 5 → WeightVector) (c : WeightVector) : WeightVector :=
  fun j => ∑ i, c i * B i j

def positiveSpan (B : Fin 5 → WeightVector) : Set WeightVector :=
  {w | ∃ c : WeightVector, (∀ i, 0 ≤ c i) ∧ w = linearCombination B c}

def realRay (p : Fin 11) : WeightVector := fun i => (ray p i : ℝ)

def chartRows (a : Fin 29) : Fin 5 → WeightVector := fun i => realRay ((chart a).point i)

def toricCone (a : Fin 29) : Set WeightVector := positiveSpan (chartRows a)

/-- A star subdivision covers the original cone by replacing one
generator at a time among those appearing with positive coefficient. -/
theorem starSubdivision_cover (B : Fin 5 → WeightVector) (u : WeightVector)
    (hu : ∀ i, 0 ≤ u i) (hu' : ∃ i, 0 < u i)
    (w : WeightVector) (hw : w ∈ positiveSpan B) :
    ∃ i : Fin 5, 0 < u i ∧ w ∈ positiveSpan (Function.update B i (linearCombination B u)) := by
  classical
  obtain ⟨c,hc,rfl⟩ := hw
  let I := Finset.univ.filter (fun i : Fin 5 => 0 < u i)
  have hI : I.Nonempty := by
    obtain ⟨i,hi⟩ := hu'
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let f (i : Fin 5) := c i / u i
  obtain ⟨i,hi,hmin⟩ := Finset.exists_mem_eq_inf' hI f
  have hi' := (Finset.mem_filter.mp hi).2
  let t := f i
  have ht : 0 ≤ t := div_nonneg (hc i) hi'.le
  have hti : t*u i = c i := div_mul_cancel₀ _ hi'.ne'
  have hBound (j : Fin 5) : 0 ≤ c j - t*u j := by
    by_cases hj : 0 < u j
    · have hj' : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
      have hle : t ≤ c j / u j := by
        change f i ≤ f j
        rw [← hmin]
        exact Finset.inf'_le _ hj'
      exact sub_nonneg.mpr ((le_div_iff₀ hj).mp hle)
    · have hz : u j = 0 := le_antisymm (le_of_not_gt hj) (hu j)
      simpa [hz] using hc j
  let e (j : Fin 5) := if j = i then t else c j - t*u j
  refine ⟨i,hi',e,fun j => ?_,?_⟩
  · by_cases hj : j = i <;> simp [e,hj,ht,hBound]
  funext k
  change (∑ j, c j*B j k) = ∑ j, e j * (Function.update B i (linearCombination B u)) j k
  have hTerm (j : Fin 5) :
      e j * (Function.update B i (linearCombination B u)) j k =
        (c j-t*u j)*B j k + if j = i then t*(linearCombination B u) k else 0 := by
    by_cases hj : j = i
    · subst j
      simp [e,hti]
    · simp [e,hj,Function.update_of_ne hj]
  simp_rw [hTerm]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ i)]
  simp_rw [sub_mul,mul_assoc,Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold linearCombination
  ring

/-- The common face is expressed in the generator coordinates of the
first cone and supported on its rays that also belong to the second. -/
def commonRaySpan (a b : Fin 29) : Set WeightVector :=
  {w | ∃ c : WeightVector, (∀ i, 0 ≤ c i) ∧
    (∀ i, ¬ rayInChart ((chart a).point i) b → c i = 0) ∧
    w = linearCombination (chartRows a) c}

private theorem sepEvaluation (a b : Fin 29) (c : WeightVector) :
    (∑ j, (pairSeparator a b j : ℝ) * linearCombination (chartRows a) c j) =
      ∑ i, c i * (separatorValue a b ((chart a).point i) : ℝ) := by
  unfold linearCombination
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  push_cast [separatorValue]
  simp only [chartRows,realRay,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem sepEvaluation_second (a b : Fin 29) (c : WeightVector) :
    (∑ j, (pairSeparator a b j : ℝ) * linearCombination (chartRows b) c j) =
      ∑ i, c i * (separatorValue a b ((chart b).point i) : ℝ) := by
  unfold linearCombination
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  push_cast [separatorValue]
  simp only [chartRows,realRay,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- For distinct charts the relative interiors are disjoint and the
common face uses only the shared rays. -/
theorem intersection_has_common_ray_coordinates (a b : Fin 29) (hne : a ≠ b)
    {w : WeightVector} (hwA : w ∈ toricCone a) (hwB : w ∈ toricCone b) : w ∈ commonRaySpan a b := by
  obtain ⟨c,hc,ha⟩ := hwA
  obtain ⟨d,hd,hb⟩ := hwB
  have hA (i : Fin 5) : 0 ≤ c i * (separatorValue a b ((chart a).point i) : ℝ) := by
    have h := pairSeparator_on_first a b hne i
    dsimp only at h
    split at h
    · exact mul_nonneg (hc i) (by exact_mod_cast h.ge)
    · exact mul_nonneg (hc i) (by exact_mod_cast h.le)
  have hB (i : Fin 5) : d i * (separatorValue a b ((chart b).point i) : ℝ) ≤ 0 := by
    have h := pairSeparator_on_second a b hne i
    dsimp only at h
    split at h
    · exact mul_nonpos_of_nonneg_of_nonpos (hd i) (by exact_mod_cast h.le)
    · exact mul_nonpos_of_nonneg_of_nonpos (hd i) (by exact_mod_cast h.le)
  have hEq : (∑ i, c i * (separatorValue a b ((chart a).point i) : ℝ)) =
      ∑ i, d i * (separatorValue a b ((chart b).point i) : ℝ) := by
    rw [← sepEvaluation,← sepEvaluation_second,← ha,← hb]
  have hzero : (∑ i, c i * (separatorValue a b ((chart a).point i) : ℝ)) = 0 :=
    le_antisymm (hEq.le.trans (Finset.sum_nonpos (fun i _ => hB i)))
      (Finset.sum_nonneg (fun i _ => hA i))
  refine ⟨c,hc,fun i hi => ?_,ha⟩
  have hs := pairSeparator_on_first a b hne i
  dsimp only at hs
  rw [if_neg hi] at hs
  have hcast : (separatorValue a b ((chart a).point i) : ℝ) ≠ 0 := by
    exact_mod_cast hs.ne'
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hA i)).mp hzero i
    (Finset.mem_univ i))).resolve_right hcast

theorem common_ray_coordinates_intersection (a b : Fin 29) {w : WeightVector}
    (hw : w ∈ commonRaySpan a b) : w ∈ toricCone a ∩ toricCone b := by
  classical
  obtain ⟨c,hc,hZero,rfl⟩ := hw
  refine ⟨⟨c,hc,rfl⟩,?_⟩
  let P (i j : Fin 5) := (chart a).point i = (chart b).point j
  let d (j : Fin 5) := ∑ i, if P i j then c i else 0
  refine ⟨d,fun j => Finset.sum_nonneg (fun i _ => ?_),?_⟩
  · split <;> simp [hc]
  funext k
  change (∑ i, c i*chartRows a i k) = ∑ j, d j*chartRows b j k
  unfold d
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : rayInChart ((chart a).point i) b
  · obtain ⟨j,hj⟩ := h
    rw [Finset.sum_eq_single j]
    · have hP : P i j := hj
      simp only [hP,if_pos,chartRows,hj]
    · intro l _ hlj
      have hP : ¬ P i l := fun certified => hlj (chart_points_injective b (certified.symm.trans hj))
      simp [hP]
    · simp
  · rw [hZero i h,zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have hP : ¬ P i j := fun certified => h ⟨j,certified⟩
    simp [hP]

theorem toricCone_intersection (a b : Fin 29) (h : a ≠ b) :
    toricCone a ∩ toricCone b = commonRaySpan a b :=
  Set.Subset.antisymm (fun _ hw => intersection_has_common_ray_coordinates a b h hw.1 hw.2)
    (fun _ hw => common_ray_coordinates_intersection a b hw)

#print axioms starSubdivision_cover
#print axioms intersection_has_common_ray_coordinates
#print axioms toricCone_intersection

end
end Mumford.Cubic.Toric
