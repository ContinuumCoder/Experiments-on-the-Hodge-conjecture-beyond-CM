import Mumford.CubicFrameNormalForm

/-! The whole translated polynomial and the compact initial faces, after
the simultaneous correction in the four branch coordinates. -/

namespace Mumford.CubicPlaneConfiguration

open MvPolynomial Mumford.Cubic Mumford.CubicDivisorTransition

noncomputable section

variable {R : Type*} [CommRing R]

private def frameTaylor (A : CubicCoefficients R) (p : Fin 5 → R) (v : Fin 4 → Fin 5 → R) :
    Polynomial (BranchPolynomial R) :=
  linePolynomial (A.map C) (C ∘ p) (fun j => ∑ i, C (v i j) * X i)

/-- The original branch polynomial evaluated in the linear coordinates of
the translated finite chart. -/
def equationInFrame (A : CubicCoefficients R) (p : Fin 5 → R) (v : Fin 4 → Fin 5 → R) :
    BranchPolynomial R :=
  (frameTaylor A p v).eval 1

theorem equationInFrame_eq_finiteEquation (A : CubicCoefficients R) (p : Fin 5 → R) (v : Fin 4 → Fin 5 → R) :
    equationInFrame A p v =
      let l (j : Fin 5) : BranchPolynomial R := C (p j) + ∑ i, C (v i j) * X i
      finiteEquation (A.map C) (l 0) 1 (l 1) (l 2) (l 3) (l 4) := by
  let e := Polynomial.evalRingHom (1 : BranchPolynomial R)
  let l (j : Fin 5) : BranchPolynomial R := C (p j) + ∑ i, C (v i j) * X i
  let t (j : Fin 5) : Polynomial (BranchPolynomial R) :=
    Polynomial.C (C (p j)) + Polynomial.X * Polynomial.C (∑ i, C (v i j) * X i)
  have he : ((A.map C).map Polynomial.C).map e = A.map (C : R →+* BranchPolynomial R) := by
    cases A
    simp [CubicCoefficients.map, LinearCoefficients.map, e]
  have ht (j : Fin 5) : e (t j) = l j := by
    change (t j).eval 1 = l j
    simp only [l, t, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, one_mul]
  change e (finiteEquation ((A.map C).map Polynomial.C) (t 0) 1 (t 1) (t 2) (t 3) (t 4)) =
    finiteEquation (A.map C) (l 0) 1 (l 1) (l 2) (l 3) (l 4)
  rw [map_finiteEquation, he, map_one, ht, ht, ht, ht, ht]

theorem radialExpansion_equationInFrame (A : CubicCoefficients R) (p : Fin 5 → R)
    (v : Fin 4 → Fin 5 → R) : radialExpansion (equationInFrame A p v) = frameTaylor A p v := by
  let f := frameTaylor A p v
  have hcoeff (n : ℕ) : (f.coeff n).IsHomogeneous n := frameLineCoefficient_isHomogeneous A p v n
  change radialExpansion (f.eval 1) = f
  conv_lhs => rw [f.as_sum_support_C_mul_X_pow]
  rw [Polynomial.eval_finsetSum, map_sum]
  conv_rhs => rw [f.as_sum_support_C_mul_X_pow]
  apply Finset.sum_congr rfl
  intro n _
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, one_pow, mul_one,
    radialExpansion_homogeneous _ _ (hcoeff n), mul_comm]

private def translatedCubic (κ : R) : BranchPolynomial R := C κ * X 0 * X 1 * X 2

private theorem translatedCubic_homogeneous (κ : R) : (translatedCubic κ).IsHomogeneous 3 := by
  unfold translatedCubic
  exact ((isHomogeneous_C_mul_X κ 0).mul (isHomogeneous_X _ _)).mul (isHomogeneous_X _ _)

/-- The degree-five remainder follows from the actual low Taylor coefficients. -/
theorem equationInFrame_remainder (A : CubicCoefficients R) (p : Fin 5 → R)
    (v : Fin 4 → Fin 5 → R) (κ : R)
    (hlow : ∀ n < 3, frameLineCoefficient A p v n = 0)
    (hthree : frameLineCoefficient A p v 3 = translatedCubic κ) :
    ∃ G : BranchPolynomial R, (∀ d ∈ G.support, 5 ≤ d.degree) ∧
      equationInFrame A p v = translatedCubic κ + frameLineCoefficient A p v 4 + G := by
  let Q := frameLineCoefficient A p v 4
  let G := equationInFrame A p v - (translatedCubic κ + Q)
  refine ⟨G, ?_, by dsimp only [G, Q]; ring⟩
  apply (radialExpansion_dvd_iff _ 5).mp
  rw [Polynomial.X_pow_dvd_iff, show radialExpansion G = radialExpansion (equationInFrame A p v) -
        (radialExpansion (translatedCubic κ) + radialExpansion Q) by simp [G],
    radialExpansion_equationInFrame, radialExpansion_homogeneous _ 3 (translatedCubic_homogeneous κ),
    radialExpansion_homogeneous _ 4 (frameLineCoefficient_isHomogeneous A p v 4)]
  intro i hi
  rw [mul_comm (Polynomial.X ^ 3), mul_comm (Polynomial.X ^ 4), Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coeff_monomial, Polynomial.coeff_monomial]
  change frameLineCoefficient A p v i - _ = 0
  interval_cases i <;> simp [hlow, hthree]

private theorem branchToNewton_injective : Function.Injective branchToNewton := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | cases h

private theorem branchToNewton_z_not_in_range : NewtonVariable.z ∉ Set.range branchToNewton := by
  rintro ⟨i, h⟩
  fin_cases i <;> cases h

private theorem branchRemainder_rename {K : Type*} [Field K] (G : BranchPolynomial K)
    (hG : ∀ d ∈ G.support, 5 ≤ d.degree) :
    ∀ d ∈ (rename branchToNewton G).support, d .z = 0 ∧ 5 ≤ ∑ i, d i := by
  intro d hd
  rw [support_rename_of_injective branchToNewton_injective] at hd
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
  exact ⟨Finsupp.mapDomain_of_notMem_range e NewtonVariable.z branchToNewton_z_not_in_range,
    by simpa only [← Finsupp.degree_eq_sum, Finsupp.degree_mapDomain] using hG e he⟩

/-- The exact equation after the simultaneous correction, including the
remainder, with the original completed square left fixed. -/
theorem correctedEquationInFrame_normalForm {K : Type*} [Field K] (A : CubicCoefficients K) (p : Fin 5 → K)
    (v : Fin 4 → Fin 5 → K) (κ : Kˣ)
    (hlow : ∀ n < 3, frameLineCoefficient A p v n = 0)
    (hthree : frameLineCoefficient A p v 3 = C (κ : K) * X 0 * X 1 * X 2) :
    ∃ (D : Fin 4 → BranchPolynomial K) (G : MvPolynomial NewtonVariable K),
      D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
      (∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i) ∧
      X .z ^ 2 + rename branchToNewton (branchCorrection D (equationInFrame A p v)) =
        normalizedLocalPolynomial (κ : K) ((linePolynomial A p (v 3)).coeff 4)
          (fun a => nonconstantAxisQuartic A p (v (branchAxisIndex a).castSucc) (v 3)) + G := by
  let Q := frameLineCoefficient A p v 4
  obtain ⟨G, hG, heq⟩ := equationInFrame_remainder A p v (κ : K) hlow hthree
  obtain ⟨D, hT, hD, hCorrection⟩ := quartic_correction_with_higher_terms κ Q
    (frameLineCoefficient_isHomogeneous A p v 4)
  let E := branchCorrection D (equationInFrame A p v) - (translatedCubic (κ : K) + pureAxisPart Q)
  have hE : ∀ d ∈ E.support, 5 ≤ d.degree := by
    change ∀ d ∈ (branchCorrection D (equationInFrame A p v) - (translatedCubic (κ : K) + pureAxisPart Q)).support,
      5 ≤ d.degree
    rw [heq]
    exact hCorrection G hG
  have hadd : branchCorrection D (equationInFrame A p v) = translatedCubic (κ : K) + pureAxisPart Q + E := by
    dsimp only [E]
    ring
  have hCubic : rename branchToNewton (translatedCubic (κ : K)) = cubicFaceMonomial (κ : K) := by
    simp only [translatedCubic, cubicFaceMonomial, map_mul, rename_C, rename_X]
    rfl
  refine ⟨D, rename branchToNewton E, hT, hD, branchRemainder_rename E hE, ?_⟩
  rw [hadd, map_add (rename branchToNewton), map_add (rename branchToNewton), hCubic,
    show Q = frameLineCoefficient A p v 4 from rfl, pureAxisPart_frame_eq_newton]
  simp only [normalizedLocalPolynomial, ← add_assoc]

/-- The corrected finite chart has the prescribed Newton initial
polynomial for every supporting weight. -/
theorem correctedEquationInFrame_initial {K : Type*} [Field K] (A : CubicCoefficients K) (p : Fin 5 → K)
    (v : Fin 4 → Fin 5 → K) (κ : Kˣ)
    (hlow : ∀ n < 3, frameLineCoefficient A p v n = 0)
    (hthree : frameLineCoefficient A p v 3 = C (κ : K) * X 0 * X 1 * X 2) :
    ∃ D : Fin 4 → BranchPolynomial K, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
      ∀ {w : NewtonVariable → ℝ} {m : ℝ}, NewtonSupportingWeight w m →
        weightedHomogeneousComponent w m
            (X .z ^ 2 + rename branchToNewton (branchCorrection D (equationInFrame A p v))) =
          compactInitialFace (κ : K) ((linePolynomial A p (v 3)).coeff 4)
            (fun a => nonconstantAxisQuartic A p (v (branchAxisIndex a).castSucc) (v 3)) w m := by
  obtain ⟨D, G, hT, hD, hG, h⟩ := correctedEquationInFrame_normalForm A p v κ hlow hthree
  refine ⟨D, hT, hD, fun hw => ?_⟩
  rw [h]
  exact initial_normalizedLocalPolynomial_add_high_degree hw _ _ _ _ hG

#print axioms equationInFrame_eq_finiteEquation
#print axioms equationInFrame_remainder
#print axioms correctedEquationInFrame_normalForm
#print axioms correctedEquationInFrame_initial

end

end Mumford.CubicPlaneConfiguration
