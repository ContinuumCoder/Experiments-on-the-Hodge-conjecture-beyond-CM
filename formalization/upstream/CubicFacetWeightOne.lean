import MumfordUpstream.CubicWeightedPoleChart

/-! The first weighted residue reads the three linear coefficients
belonging to the weight-one coordinates. -/

namespace MumfordUpstream.CubicWeightedPoleChart

open Mumford.Cubic

noncomputable section

private theorem firstFacet_weight_explicit (d : NewtonVariable →₀ ℕ) :
    Finsupp.weight firstCompactFacetWeight d =
      2 * d .z + d .t + 2 * d .p + d .q + d .r := by
  classical
  have hU : (Finset.univ : Finset NewtonVariable) = {.z, .t, .p, .q, .r} := by
    ext i
    cases i <;> simp
  rw [Finsupp.weight_eq_sum, hU]
  simp [firstCompactFacetWeight, nsmul_eq_mul]
  ring

theorem firstFacet_weightOne_iff (d : NewtonVariable →₀ ℕ) :
    Finsupp.weight firstCompactFacetWeight d = 1 ↔
      d = Finsupp.single .q 1 ∨ d = Finsupp.single .r 1 ∨ d = Finsupp.single .t 1 := by
  constructor
  · intro h
    rw [firstFacet_weight_explicit] at h
    have hz : d .z = 0 := by omega
    have hp : d .p = 0 := by omega
    have hShape :
        (d .q = 1 ∧ d .r = 0 ∧ d .t = 0) ∨
          (d .q = 0 ∧ d .r = 1 ∧ d .t = 0) ∨
          (d .q = 0 ∧ d .r = 0 ∧ d .t = 1) := by omega
    rcases hShape with ⟨hq,hr,ht⟩ | ⟨hq,hr,ht⟩ | ⟨hq,hr,ht⟩
    · left
      ext i
      cases i <;> simp [hz,hp,hq,hr,ht, Finsupp.single_apply]
    · right
      left
      ext i
      cases i <;> simp [hz,hp,hq,hr,ht, Finsupp.single_apply]
    · right
      right
      ext i
      cases i <;> simp [hz,hp,hq,hr,ht, Finsupp.single_apply]
  · rintro (rfl | rfl | rfl) <;> simp [firstFacet_weight_explicit, Finsupp.single_apply]

/-- For a numerator vanishing at the origin, no monomial can have
radial weight less than one. -/
theorem firstFacet_support_minOne_of_const_eq_zero {K : Type*} [Field K]
    (N : MvPolynomial NewtonVariable K) (hN : N.coeff 0 = 0) :
    ∀ d ∈ N.support, 1 ≤ Finsupp.weight firstCompactFacetWeight d := by
  intro d hd
  by_contra! h
  rw [firstFacet_weight_explicit] at h
  have he : d = 0 := by
    ext i
    cases i <;> change d _ = 0 <;> omega
  exact (MvPolynomial.mem_support_iff.mp hd) (he.symm ▸ hN)

/-- Coefficients read by the radial residue before the coordinate
of weight one used in the denominator is set equal to one. -/
theorem firstFacet_weightOne_component {K : Type*} [Field K]
    (N : MvPolynomial NewtonVariable K) :
    MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 1 N =
      MvPolynomial.C (N.coeff (Finsupp.single .q 1)) * MvPolynomial.X .q +
      MvPolynomial.C (N.coeff (Finsupp.single .r 1)) * MvPolynomial.X .r +
      MvPolynomial.C (N.coeff (Finsupp.single .t 1)) * MvPolynomial.X .t := by
  have hsep (i j : NewtonVariable) (h : i ≠ j) :
      (Finsupp.single i 1 : NewtonVariable →₀ ℕ) ≠ Finsupp.single j 1 := by
    intro he
    have hv := congrArg (fun d : NewtonVariable →₀ ℕ => d i) he
    simp [Finsupp.single_apply, h, Ne.symm h] at hv
  have hqr := hsep .q .r (by decide)
  have hqt := hsep .q .t (by decide)
  have hrt := hsep .r .t (by decide)
  ext d
  rw [MvPolynomial.coeff_weightedHomogeneousComponent]
  by_cases hq : d = Finsupp.single .q 1
  · subst d
    simp [firstFacet_weightOne_iff, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X, Ne.symm hqr, Ne.symm hqt]
  by_cases hr : d = Finsupp.single .r 1
  · subst d
    simp [firstFacet_weightOne_iff, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X, hqr, Ne.symm hrt]
  by_cases ht : d = Finsupp.single .t 1
  · subst d
    simp [firstFacet_weightOne_iff, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X, hqt, hrt]
  simp [firstFacet_weightOne_iff, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hq,hr,ht,
    Ne.symm hq, Ne.symm hr, Ne.symm ht]

#print axioms firstFacet_weightOne_component

end
end MumfordUpstream.CubicWeightedPoleChart
