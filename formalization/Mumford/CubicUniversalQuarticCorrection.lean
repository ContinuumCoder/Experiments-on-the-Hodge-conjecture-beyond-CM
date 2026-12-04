import Mumford.CubicLineHomogeneity

/-! Removal of the mixed quartic terms for both moving Newton charts.
The first three coordinates are the cubic factors and the fourth is `t`. -/

namespace Mumford.CubicPlaneConfiguration

open MvPolynomial

noncomputable section

set_option maxHeartbeats 1800000

variable {R : Type*} [CommRing R]

private abbrev Exp := Fin 4 →₀ ℕ
abbrev BranchPolynomial (R : Type*) [CommRing R] := MvPolynomial (Fin 4) R

/-- Restriction to the indicated branch coordinates, with all other
coordinates set to zero. -/
def restrictBranchCoordinates (s : Finset (Fin 4)) : BranchPolynomial R →ₐ[R] BranchPolynomial R :=
  MvPolynomial.aeval (fun j => if j ∈ s then X j else 0)

private theorem restrict_monomial (s : Finset (Fin 4)) (d : Exp) (c : R) :
    restrictBranchCoordinates s (monomial d c) = if d.support ⊆ s then monomial d c else 0 := by
  classical
  rw [restrictBranchCoordinates, aeval_monomial]
  change C c * (∏ j ∈ d.support, (if j ∈ s then X j else 0) ^ d j) = _
  by_cases h : d.support ⊆ s
  · simp only [h, ↓reduceIte]
    rw [monomial_eq]
    congr 1
    refine Finset.prod_congr rfl (fun j hj => ?_)
    simp [h hj]
  · simp only [h, ↓reduceIte]
    obtain ⟨j,hj,hnj⟩ : ∃ j ∈ d.support, j ∉ s := by
      by_contra! hnot
      exact h (fun _ hj => hnot _ hj)
    have hz : (∏ j ∈ d.support, (if j ∈ s then X j else 0 : BranchPolynomial R) ^ d j) = 0 := by
      apply Finset.prod_eq_zero hj
      simp only [hnj, ↓reduceIte, zero_pow (Finsupp.mem_support_iff.mp hj)]
    rw [hz, mul_zero]

/-- The sum of the three axes through `t`, with the common `t`-axis term
counted exactly once. These are the quartic terms retained by the Newton
normal form. -/
def pureAxisPart (Q : BranchPolynomial R) : BranchPolynomial R :=
  restrictBranchCoordinates ({0,3} : Finset (Fin 4)) Q +
  restrictBranchCoordinates ({1,3} : Finset (Fin 4)) Q +
  restrictBranchCoordinates ({2,3} : Finset (Fin 4)) Q -
    (restrictBranchCoordinates {3} Q + restrictBranchCoordinates {3} Q)

private theorem support_subset_iff (d : Exp) (s : Finset (Fin 4)) :
    d.support ⊆ s ↔ ∀ j, j ∉ s → d j = 0 := by
  constructor
  · intro h j hj
    by_contra hn
    exact hj (h (Finsupp.mem_support_iff.mpr hn))
  · intro h j hj
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hj) (h j hn)

private theorem support_axis0 (d : Exp) : d.support ⊆ ({0,3} : Finset (Fin 4)) ↔ d 1 = 0 ∧ d 2 = 0 := by
  rw [support_subset_iff]
  constructor
  · intro h
    exact ⟨h 1 (by decide), h 2 (by decide)⟩
  · intro ⟨h1,h2⟩ j hj
    fin_cases j <;> simp_all

private theorem support_axis1 (d : Exp) : d.support ⊆ ({1,3} : Finset (Fin 4)) ↔ d 0 = 0 ∧ d 2 = 0 := by
  rw [support_subset_iff]
  constructor
  · intro h
    exact ⟨h 0 (by decide), h 2 (by decide)⟩
  · intro ⟨h0,h2⟩ j hj
    fin_cases j <;> simp_all

private theorem support_axis2 (d : Exp) : d.support ⊆ ({2,3} : Finset (Fin 4)) ↔ d 0 = 0 ∧ d 1 = 0 := by
  rw [support_subset_iff]
  constructor
  · intro h
    exact ⟨h 0 (by decide), h 1 (by decide)⟩
  · intro ⟨h0,h1⟩ j hj
    fin_cases j <;> simp_all

private theorem support_axis3 (d : Exp) : d.support ⊆ ({3} : Finset (Fin 4)) ↔ d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0 := by
  rw [support_subset_iff]
  constructor
  · intro h
    exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide)⟩
  · intro ⟨h0,h1,h2⟩ j hj
    fin_cases j <;> simp_all

private def removePair (d : Exp) (i j : Fin 4) : Exp := d - (Finsupp.single i 1 + Finsupp.single j 1)

private theorem removePair_add (d : Exp) (i j : Fin 4) (hij : i ≠ j) (hi : d i ≠ 0) (hj : d j ≠ 0) :
    (Finsupp.single i 1 + Finsupp.single j 1) + removePair d i j = d := by
  rw [add_comm]
  apply tsub_add_cancel_of_le
  intro k
  by_cases hki : k = i
  · subst k
    simpa [Finsupp.single_apply, hij, Ne.symm hij] using (Nat.one_le_iff_ne_zero.mpr hi)
  · by_cases hkj : k = j
    · subst k
      simpa [Finsupp.single_apply, hki, Ne.symm hki] using (Nat.one_le_iff_ne_zero.mpr hj)
    · simp [hki, hkj]

private theorem pair_mul_removed_monomial (d : Exp) (i j : Fin 4) (c : R)
    (hij : i ≠ j) (hi : d i ≠ 0) (hj : d j ≠ 0) :
    X i * X j * monomial (removePair d i j) c = monomial d c := by
  simp only [MvPolynomial.X, monomial_mul_monomial, one_mul]
  rw [removePair_add d i j hij hi hj]

private theorem removed_monomial_homogeneous (d : Exp) (i j : Fin 4) (c : R)
    (hd : d.degree = 4) (hij : i ≠ j) (hi : d i ≠ 0) (hj : d j ≠ 0) :
    (monomial (removePair d i j) c : BranchPolynomial R).IsHomogeneous 2 := by
  have h := congrArg Finsupp.degree (removePair_add d i j hij hi hj)
  simp only [map_add, Finsupp.degree_single] at h
  have he : (removePair d i j).degree = 2 := by omega
  apply MvPolynomial.isHomogeneous_monomial
  exact he

private def mixedPQ (d : Exp) (c : R) : BranchPolynomial R :=
  if d 0 ≠ 0 ∧ d 1 ≠ 0 then monomial (removePair d 0 1) c else 0

private def mixedPR (d : Exp) (c : R) : BranchPolynomial R :=
  if d 0 ≠ 0 ∧ d 1 = 0 ∧ d 2 ≠ 0 then monomial (removePair d 0 2) c else 0

private def mixedQR (d : Exp) (c : R) : BranchPolynomial R :=
  if d 0 = 0 ∧ d 1 ≠ 0 ∧ d 2 ≠ 0 then monomial (removePair d 1 2) c else 0

private theorem monomial_decomposition (d : Exp) (c : R) :
    monomial d c = pureAxisPart (monomial d c) + X 0 * X 1 * mixedPQ d c +
      X 0 * X 2 * mixedPR d c + X 1 * X 2 * mixedQR d c := by
  simp only [pureAxisPart, restrict_monomial, support_axis0, support_axis1, support_axis2,
    support_axis3, mixedPQ, mixedPR, mixedQR]
  by_cases h0 : d 0 = 0 <;> by_cases h1 : d 1 = 0 <;> by_cases h2 : d 2 = 0 <;>
    simp [h0, h1, h2, pair_mul_removed_monomial, show (0 : Fin 4) ≠ 1 by decide,
      show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 2 by decide]

private theorem pureAxisPart_sum (Q : BranchPolynomial R) :
    pureAxisPart Q = ∑ d ∈ Q.support, pureAxisPart (monomial d (Q.coeff d)) := by
  conv_lhs => rw [MvPolynomial.as_sum Q]
  simp only [pureAxisPart, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

/-- Once the three axis restrictions have been retained, a homogeneous
quartic has only mixed terms, each with two different cubic coordinates.
The three quotients are homogeneous quadratics. -/
theorem quartic_decomposition (Q : BranchPolynomial R) (hQ : Q.IsHomogeneous 4) :
    ∃ (A B D : BranchPolynomial R), A.IsHomogeneous 2 ∧ B.IsHomogeneous 2 ∧ D.IsHomogeneous 2 ∧
      Q = pureAxisPart Q + X 0 * X 1 * A + X 0 * X 2 * B + X 1 * X 2 * D := by
  let A := ∑ d ∈ Q.support, mixedPQ d (Q.coeff d)
  let B := ∑ d ∈ Q.support, mixedPR d (Q.coeff d)
  let D := ∑ d ∈ Q.support, mixedQR d (Q.coeff d)
  have hdeg (d : Exp) (hd : d ∈ Q.support) : d.degree = 4 := by
    rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
    exact hQ (mem_support_iff.mp hd)
  refine ⟨A,B,D,?_,?_,?_,?_⟩
  · apply IsHomogeneous.sum
    intro d hd
    unfold mixedPQ
    split
    · rename_i h
      exact removed_monomial_homogeneous d 0 1 _ (hdeg d hd) (by decide) h.1 h.2
    · exact isHomogeneous_zero _ _ _
  · apply IsHomogeneous.sum
    intro d hd
    unfold mixedPR
    split
    · rename_i h
      exact removed_monomial_homogeneous d 0 2 _ (hdeg d hd) (by decide) h.1 h.2.2
    · exact isHomogeneous_zero _ _ _
  · apply IsHomogeneous.sum
    intro d hd
    unfold mixedQR
    split
    · rename_i h
      exact removed_monomial_homogeneous d 1 2 _ (hdeg d hd) (by decide) h.2.1 h.2.2
    · exact isHomogeneous_zero _ _ _
  · conv_lhs => rw [MvPolynomial.as_sum Q]
    rw [pureAxisPart_sum Q]
    simp only [A, B, D, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    exact monomial_decomposition d (Q.coeff d)

#print axioms quartic_decomposition

private theorem restrictBranchCoordinates_homogeneous (s : Finset (Fin 4)) (Q : BranchPolynomial R)
    (n : ℕ) (hQ : Q.IsHomogeneous n) : (restrictBranchCoordinates s Q).IsHomogeneous n := by
  change (eval₂ C (fun j => if j ∈ s then X j else 0) Q).IsHomogeneous n
  have hg (j : Fin 4) : (if j ∈ s then X j else 0 : BranchPolynomial R).IsHomogeneous 1 := by
    split <;> first | exact isHomogeneous_X _ _ | exact isHomogeneous_zero _ _ _
  simpa only [one_mul] using hQ.eval₂ C _ (isHomogeneous_C _) hg

theorem pureAxisPart_homogeneous (Q : BranchPolynomial R) (n : ℕ) (hQ : Q.IsHomogeneous n) :
    (pureAxisPart Q).IsHomogeneous n := by
  unfold pureAxisPart
  exact (((restrictBranchCoordinates_homogeneous _ Q n hQ).add
    (restrictBranchCoordinates_homogeneous _ Q n hQ)).add
    (restrictBranchCoordinates_homogeneous _ Q n hQ)).sub
      ((restrictBranchCoordinates_homogeneous _ Q n hQ).add (restrictBranchCoordinates_homogeneous _ Q n hQ))

/-- Choose the simultaneous quadratic correction, dividing only by the
coefficient of the cubic term. No change is made to the `t` coordinate. -/
theorem quartic_correction_exists (κ : Rˣ) (Q : BranchPolynomial R) (hQ : Q.IsHomogeneous 4) :
    ∃ D : Fin 4 → BranchPolynomial R, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
      Q + C (κ : R) * (D 0 * X 1 * X 2 + X 0 * D 1 * X 2 + X 0 * X 1 * D 2) = pureAxisPart Q := by
  obtain ⟨A,B,G,hA,hB,hG,he⟩ := quartic_decomposition Q hQ
  let c : BranchPolynomial R := C (-(↑κ⁻¹ : R))
  let D : Fin 4 → BranchPolynomial R := ![c * G, c * B, c * A, 0]
  refine ⟨D,rfl,?_,?_⟩
  · intro i
    fin_cases i
    · exact hG.C_mul _
    · exact hB.C_mul _
    · exact hA.C_mul _
    · exact isHomogeneous_zero _ _ _
  · have hcancel : C (κ : R) * c = -1 := by
      dsimp only [c]
      rw [← map_mul, mul_neg, Units.mul_inv, map_neg, map_one]
    calc
      _ = Q + (C (κ : R) * c) * (X 0 * X 1 * A + X 0 * X 2 * B + X 1 * X 2 * G) := by
        change Q + C (κ : R) * ((c * G) * X 1 * X 2 + X 0 * (c * B) * X 2 + X 0 * X 1 * (c * A)) = _
        ring
      _ = pureAxisPart Q := by
        rw [hcancel]
        linear_combination he

#print axioms pureAxisPart_homogeneous
#print axioms quartic_correction_exists

end

end Mumford.CubicPlaneConfiguration
