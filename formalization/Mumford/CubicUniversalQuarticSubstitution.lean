import Mumford.CubicUniversalQuarticCorrection
import Mathlib.Algebra.Polynomial.Div

/-! Simultaneous quadratic correction in the actual branch coordinates.
A radial parameter records the total degree, so divisibility by its fifth
power is the exact remainder assertion. -/

namespace Mumford.CubicPlaneConfiguration

open MvPolynomial
open scoped Polynomial

noncomputable section

set_option maxHeartbeats 1500000

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem scaled_eval_monomial (f : R →+* S) (g : Fin 4 → S) (s : S)
    (d : Fin 4 →₀ ℕ) (c : R) :
    eval₂Hom f (fun i => s * g i) (monomial d c) = s ^ d.degree * eval₂Hom f g (monomial d c) := by
  simp only [eval₂Hom_monomial, Finsupp.prod, mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  ring

private theorem scaled_eval_homogeneous (f : R →+* S) (g : Fin 4 → S) (s : S)
    (Q : BranchPolynomial R) (n : ℕ) (hQ : Q.IsHomogeneous n) :
    eval₂Hom f (fun i => s * g i) Q = s ^ n * eval₂Hom f g Q := by
  conv_lhs => rw [MvPolynomial.as_sum Q]
  conv_rhs => rw [MvPolynomial.as_sum Q]
  simp only [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hh : d.degree = n := by
    rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
    exact hQ (MvPolynomial.mem_support_iff.mp hd)
  rw [scaled_eval_monomial, hh]

/-- The formal radial parameter makes each homogeneous component appear
as the coefficient of its total degree. -/
def radialExpansion : BranchPolynomial R →+* (BranchPolynomial R)[X] :=
  eval₂Hom (Polynomial.C.comp MvPolynomial.C) (fun i => Polynomial.X * Polynomial.C (X i))

private theorem constant_eval :
    (eval₂Hom (Polynomial.C.comp MvPolynomial.C) (fun i : Fin 4 => Polynomial.C (X i : BranchPolynomial R))) =
      (Polynomial.C : BranchPolynomial R →+* (BranchPolynomial R)[X]) := by
  apply MvPolynomial.ringHom_ext <;> intro x <;> simp

theorem radialExpansion_homogeneous (Q : BranchPolynomial R) (n : ℕ) (hQ : Q.IsHomogeneous n) :
    radialExpansion Q = Polynomial.X ^ n * Polynomial.C Q := by
  rw [radialExpansion, scaled_eval_homogeneous _ _ _ Q n hQ, constant_eval]

private theorem radialExpansion_monomial (d : Fin 4 →₀ ℕ) (c : R) :
    radialExpansion (monomial d c) = Polynomial.monomial d.degree (monomial d c) := by
  rw [radialExpansion, scaled_eval_monomial, constant_eval, mul_comm, Polynomial.C_mul_X_pow_eq_monomial]

theorem radialExpansion_coeff (Q : BranchPolynomial R) (n : ℕ) :
    (radialExpansion Q).coeff n = homogeneousComponent n Q := by
  conv_lhs => rw [MvPolynomial.as_sum Q]
  rw [homogeneousComponent_apply, Finset.sum_filter]
  simp only [map_sum, Polynomial.finsetSum_coeff, radialExpansion_monomial, Polynomial.coeff_monomial,
    Finsupp.single_apply]

theorem radialExpansion_dvd_iff (Q : BranchPolynomial R) (n : ℕ) :
    Polynomial.X ^ n ∣ radialExpansion Q ↔ ∀ d ∈ Q.support, n ≤ d.degree := by
  rw [Polynomial.X_pow_dvd_iff]
  simp only [radialExpansion_coeff]
  constructor
  · intro h d hd
    by_contra! hlt
    have he := congrArg (fun P : BranchPolynomial R => P.coeff d) (h d.degree hlt)
    simp [coeff_homogeneousComponent] at he
    exact (MvPolynomial.mem_support_iff.mp hd) he
  · intro h j hj
    ext d
    rw [coeff_homogeneousComponent]
    by_cases hd : d.degree = j
    · rw [ite_eq_left hd]
      change Q.coeff d = 0
      by_contra hn
      exact (not_le_of_gt hj) (hd ▸ h d (MvPolynomial.mem_support_iff.mpr hn))
    · simp [hd]

#print axioms radialExpansion_coeff
#print axioms radialExpansion_dvd_iff

/-- The simultaneous substitution has identity linear part when the four
entries of `D` are homogeneous quadratics. -/
def branchCorrection (D : Fin 4 → BranchPolynomial R) : BranchPolynomial R →ₐ[R] BranchPolynomial R :=
  aeval (fun i => X i + D i)

private def correctedSeries (D : Fin 4 → BranchPolynomial R) (i : Fin 4) : (BranchPolynomial R)[X] :=
  Polynomial.C (X i) + Polynomial.X * Polynomial.C (D i)

private theorem radialExpansion_corrected (D : Fin 4 → BranchPolynomial R) (hD : ∀ i, (D i).IsHomogeneous 2)
    (Q : BranchPolynomial R) :
    radialExpansion (branchCorrection D Q) =
      eval₂Hom (Polynomial.C.comp MvPolynomial.C) (fun i => Polynomial.X * correctedSeries D i) Q := by
  have h : radialExpansion.comp (branchCorrection D).toRingHom =
      eval₂Hom (Polynomial.C.comp MvPolynomial.C) (fun i => Polynomial.X * correctedSeries D i) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [branchCorrection, radialExpansion]
    · intro i
      change radialExpansion (branchCorrection D (X i)) =
        eval₂Hom (Polynomial.C.comp MvPolynomial.C) (fun j => Polynomial.X * correctedSeries D j) (X i)
      rw [branchCorrection, aeval_X, map_add, eval₂Hom_X']
      rw [radialExpansion_homogeneous (D i) 2 (hD i)]
      simp [radialExpansion, correctedSeries, pow_two, mul_add, mul_assoc]
  exact RingHom.congr_fun h Q

private theorem correctedSeries_eval_zero (D : Fin 4 → BranchPolynomial R) (Q : BranchPolynomial R) :
    (eval₂Hom (Polynomial.C.comp MvPolynomial.C) (correctedSeries D) Q).eval 0 = Q := by
  have h : (Polynomial.evalRingHom (0 : BranchPolynomial R)).comp
      (eval₂Hom (Polynomial.C.comp MvPolynomial.C) (correctedSeries D)) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp [correctedSeries]
  exact RingHom.congr_fun h Q

private theorem radialExpansion_corrected_quartic (D : Fin 4 → BranchPolynomial R) (hD : ∀ i, (D i).IsHomogeneous 2)
    (Q : BranchPolynomial R) (hQ : Q.IsHomogeneous 4) :
    ∃ G : (BranchPolynomial R)[X], radialExpansion (branchCorrection D Q) =
      Polynomial.X ^ 4 * Polynomial.C Q + Polynomial.X ^ 5 * G := by
  let q := eval₂Hom (Polynomial.C.comp MvPolynomial.C) (correctedSeries D) Q
  have hEval : q.eval 0 = Q := correctedSeries_eval_zero D Q
  have hDiv : Polynomial.X ∣ q - Polynomial.C Q := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_sub,
      hEval, Polynomial.eval_C, sub_self]
  obtain ⟨G,hG⟩ := hDiv
  have hEq : q = Polynomial.C Q + Polynomial.X * G := by linear_combination hG
  refine ⟨G,?_⟩
  rw [radialExpansion_corrected D hD, scaled_eval_homogeneous _ _ _ Q 4 hQ]
  change Polynomial.X ^ 4 * q = _
  rw [hEq]
  ring

private def cubicTerm (κ : R) : BranchPolynomial R := C κ * X 0 * X 1 * X 2

private theorem cubicTerm_isHomogeneous (κ : R) : (cubicTerm κ).IsHomogeneous 3 := by
  unfold cubicTerm
  exact (((isHomogeneous_C _ _).mul (isHomogeneous_X _ _)).mul (isHomogeneous_X _ _)).mul
    (isHomogeneous_X _ _)

private theorem radialExpansion_corrected_cubic (D : Fin 4 → BranchPolynomial R) (hD : ∀ i, (D i).IsHomogeneous 2) (κ : R) :
    ∃ G : (BranchPolynomial R)[X], radialExpansion (branchCorrection D (cubicTerm κ)) =
      Polynomial.X ^ 3 * Polynomial.C (cubicTerm κ) +
      Polynomial.X ^ 4 * Polynomial.C (C κ * (D 0 * X 1 * X 2 + X 0 * D 1 * X 2 + X 0 * X 1 * D 2)) +
      Polynomial.X ^ 5 * G := by
  refine ⟨Polynomial.C (C κ) *
    (Polynomial.C (D 0 * D 1 * X 2 + D 0 * X 1 * D 2 + X 0 * D 1 * D 2) +
      Polynomial.X * Polynomial.C (D 0 * D 1 * D 2)), ?_⟩
  rw [radialExpansion_corrected D hD]
  simp only [cubicTerm, correctedSeries, map_mul, map_add, eval₂Hom_C, RingHom.comp_apply, eval₂Hom_X']
  ring

/-- The moving quartic is put in axis normal form by a simultaneous
quadratic change fixing `t`. All omitted terms have actual total degree
at least five in the branch variables. -/
theorem quartic_correction_mod_degree_five (κ : Rˣ) (Q : BranchPolynomial R) (hQ : Q.IsHomogeneous 4) :
    ∃ D : Fin 4 → BranchPolynomial R, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
      ∀ d ∈ (branchCorrection D (C (κ : R) * X 0 * X 1 * X 2 + Q) -
        (C (κ : R) * X 0 * X 1 * X 2 + pureAxisPart Q)).support, 5 ≤ d.degree := by
  obtain ⟨D,hT,hD,hCancel⟩ := quartic_correction_exists κ Q hQ
  refine ⟨D,hT,hD,?_⟩
  have h : Polynomial.X ^ 5 ∣ radialExpansion (branchCorrection D (cubicTerm (κ : R) + Q) -
        (cubicTerm (κ : R) + pureAxisPart Q)) := by
    obtain ⟨A,hA⟩ := radialExpansion_corrected_cubic D hD (κ : R)
    obtain ⟨B,hB⟩ := radialExpansion_corrected_quartic D hD Q hQ
    refine ⟨A + B,?_⟩
    simp only [map_sub, map_add]
    rw [hA, hB, radialExpansion_homogeneous _ 3 (cubicTerm_isHomogeneous _),
      radialExpansion_homogeneous _ 4 (pureAxisPart_homogeneous _ 4 hQ), ← hCancel]
    simp only [map_add]
    ring
  exact (radialExpansion_dvd_iff _ 5).mp h

#print axioms quartic_correction_mod_degree_five

private theorem radialExpansion_corrected_preserves_order (D : Fin 4 → BranchPolynomial R)
    (hD : ∀ i, (D i).IsHomogeneous 2) (G : BranchPolynomial R) (n : ℕ)
    (hG : ∀ d ∈ G.support, n ≤ d.degree) :
    Polynomial.X ^ n ∣ radialExpansion (branchCorrection D G) := by
  rw [radialExpansion_corrected D hD]
  conv_rhs => rw [MvPolynomial.as_sum G]
  rw [map_sum]
  apply Finset.dvd_sum
  intro d hd
  rw [scaled_eval_monomial]
  exact dvd_mul_of_dvd_left (pow_dvd_pow Polynomial.X (hG d hd)) _

/-- The same simultaneous correction normalizes any actual branch
equation with the indicated cubic and quartic terms. Higher terms remain
of degree at least five. -/
theorem quartic_correction_with_higher_terms (κ : Rˣ) (Q : BranchPolynomial R) (hQ : Q.IsHomogeneous 4) :
    ∃ D : Fin 4 → BranchPolynomial R, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
      ∀ G : BranchPolynomial R, (∀ d ∈ G.support, 5 ≤ d.degree) →
        ∀ d ∈ (branchCorrection D (C (κ : R) * X 0 * X 1 * X 2 + Q + G) -
          (C (κ : R) * X 0 * X 1 * X 2 + pureAxisPart Q)).support, 5 ≤ d.degree := by
  obtain ⟨D,hFix,hD,hCorrection⟩ := quartic_correction_mod_degree_five κ Q hQ
  refine ⟨D,hFix,hD,fun G hG => ?_⟩
  apply (radialExpansion_dvd_iff _ 5).mp
  have hEq : branchCorrection D (cubicTerm (κ : R) + Q + G) - (cubicTerm (κ : R) + pureAxisPart Q) =
      (branchCorrection D (cubicTerm (κ : R) + Q) - (cubicTerm (κ : R) + pureAxisPart Q)) + branchCorrection D G := by
    rw [map_add]
    ring
  change Polynomial.X ^ 5 ∣ radialExpansion (branchCorrection D (cubicTerm (κ : R) + Q + G) -
    (cubicTerm (κ : R) + pureAxisPart Q))
  rw [hEq, map_add]
  exact dvd_add ((radialExpansion_dvd_iff _ 5).mpr hCorrection) (radialExpansion_corrected_preserves_order D hD G 5 hG)

#print axioms quartic_correction_with_higher_terms

end

end Mumford.CubicPlaneConfiguration
