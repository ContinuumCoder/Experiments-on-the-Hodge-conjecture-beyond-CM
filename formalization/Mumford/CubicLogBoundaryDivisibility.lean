import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Regular.Pow

/-! A top-degree residue test at a normal crossings boundary.
The simultaneous condition modulo the product of the boundary
coordinates is equivalent to the separate conditions along its
components. -/

namespace Mumford.Cubic

noncomputable section

theorem boundaryNumerator_dvd_iff {A ι : Type*} [CommRing A] [DecidableEq ι]
    (E : Finset ι) (x c : ι → A)
    (hRegular : ∀ i ∈ E, ∀ j ∈ E, j ≠ i →
      IsRegular (Ideal.Quotient.mk (Ideal.span ({x i} : Set A)) (x j))) :
    (∏ i ∈ E, x i) ∣ (∑ i ∈ E, (∏ j ∈ E.erase i, x j) * c i) ↔
      ∀ i ∈ E, x i ∣ c i := by
  constructor
  · intro h i hi
    let I := Ideal.span ({x i} : Set A)
    let ρ := Ideal.Quotient.mk I
    have hx : ρ (x i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton (x i)))
    have hZero (y : A) (hy : x i ∣ y) : ρ y = 0 := by
      obtain ⟨z,rfl⟩ := hy
      rw [map_mul,hx,zero_mul]
    have hSum : ρ (∑ j ∈ E, (∏ l ∈ E.erase j, x l) * c j) = 0 :=
      hZero _ ((Finset.dvd_prod_of_mem x hi).trans h)
    rw [map_sum,Finset.sum_eq_single i] at hSum
    · rw [map_mul,map_prod] at hSum
      have hReg : IsRegular (∏ j ∈ E.erase i, ρ (x j)) := by
        apply IsRegular.prod
        intro j hj
        exact hRegular i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
      apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      apply hReg.left
      change (∏ j ∈ E.erase i, ρ (x j)) * ρ (c i) = (∏ j ∈ E.erase i, ρ (x j)) * 0
      simpa only [mul_zero] using hSum
    · intro j hj hji
      exact hZero _ ((Finset.dvd_prod_of_mem x (Finset.mem_erase.mpr ⟨hji.symm,hi⟩)).trans
        (dvd_mul_right _ _))
    · exact fun h => (h hi).elim
  · intro h
    apply Finset.dvd_sum
    intro i hi
    obtain ⟨a,ha⟩ := h i hi
    refine ⟨a,?_⟩
    rw [ha,← mul_assoc,Finset.prod_erase_mul _ _ hi]

#print axioms boundaryNumerator_dvd_iff

end
end Mumford.Cubic
