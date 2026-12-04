import Mumford.CubicUniversalQuarticSubstitution
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Basic

/-! The simultaneous polynomial correction is an analytic change of
coordinates at the singular point. -/

namespace Mumford.CubicPlaneConfiguration

open MvPolynomial
open scoped ContDiff

noncomputable section

private abbrev BranchSpace := Fin 4 → ℂ

/-- The point map that induces the polynomial substitution on the branch. -/
def analyticCorrection (D : Fin 4 → BranchPolynomial ℂ) (x : BranchSpace) : BranchSpace :=
  fun i => x i + eval x (D i)

theorem eval_branchCorrection (D : Fin 4 → BranchPolynomial ℂ) (x : BranchSpace)
    (Q : BranchPolynomial ℂ) : eval x (branchCorrection D Q) = eval (analyticCorrection D x) Q := by
  have h : (eval x).comp (branchCorrection D).toRingHom = eval (analyticCorrection D x) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [branchCorrection]
    · intro i
      change eval x (branchCorrection D (X i)) = eval (analyticCorrection D x) (X i)
      simp [branchCorrection, analyticCorrection]
  exact RingHom.congr_fun h Q

private theorem quadratic_factor_exponents (d : Fin 4 →₀ ℕ) (hd : d.degree = 2) :
    ∃ i j, d = Finsupp.single i 1 + Finsupp.single j 1 := by
  have hn : d ≠ 0 := by intro h; simp [h] at hd
  obtain ⟨i, hi⟩ := d.support_nonempty_iff.mpr hn
  let e := d - Finsupp.single i 1
  have he : e + Finsupp.single i 1 = d := by
    apply tsub_add_cancel_of_le
    exact Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  have hdeg := congrArg Finsupp.degree he
  rw [map_add, Finsupp.degree_single, hd] at hdeg
  have hOne : e.degree = 1 := by omega
  have hm : e ∈ Set.range (fun a : Fin 4 => Finsupp.single a 1) := by
    rw [Finsupp.range_single_one]
    exact hOne
  obtain ⟨j, hj⟩ := hm
  exact ⟨j, i, he.symm.trans (congrArg (· + Finsupp.single i 1) hj.symm)⟩

private theorem quadratic_factor_eval (d : Fin 4 →₀ ℕ) (hd : d.degree = 2) (c : ℂ) :
    ∃ i j : Fin 4, (∀ y : BranchSpace, eval y (monomial d c) = c * (y i * y j)) := by
  obtain ⟨i, j, rfl⟩ := quadratic_factor_exponents d hd
  refine ⟨i, j, fun y => ?_⟩
  have hp : monomial (Finsupp.single i 1 + Finsupp.single j 1) c = C c * (X i * X j) := by
    simp only [MvPolynomial.X, monomial_mul_monomial, C_mul_monomial, mul_one]
  rw [hp]
  simp

private theorem quadratic_eval_zero (Q : BranchPolynomial ℂ) (hQ : Q.IsHomogeneous 2) : eval 0 Q = 0 := by
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro d hd
  have hDegree : d.degree = 2 := by
    rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
    exact hQ (mem_support_iff.mp hd)
  obtain ⟨i, j, h⟩ := quadratic_factor_eval d hDegree (Q.coeff d)
  rw [h (0 : BranchSpace)]
  simp

private theorem quadratic_hasFDerivAt_zero (Q : BranchPolynomial ℂ) (hQ : Q.IsHomogeneous 2) :
    HasFDerivAt (fun x : BranchSpace => eval x Q) (0 : BranchSpace →L[ℂ] ℂ) 0 := by
  have h (x : BranchSpace) : eval x Q = ∑ d ∈ Q.support, eval x (monomial d (Q.coeff d)) := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum]
  simp_rw [h]
  have hm (d : Fin 4 →₀ ℕ) (hd : d ∈ Q.support) :
      HasFDerivAt (fun x : BranchSpace => eval x (monomial d (Q.coeff d))) (0 : BranchSpace →L[ℂ] ℂ) 0 := by
    have hDegree : d.degree = 2 := by
      rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
      exact hQ (mem_support_iff.mp hd)
    obtain ⟨i, j, hEval⟩ := quadratic_factor_eval d hDegree (Q.coeff d)
    simp_rw [hEval]
    have hi := (hasStrictFDerivAt_apply (𝕜 := ℂ) i (0 : BranchSpace)).hasFDerivAt
    have hj := (hasStrictFDerivAt_apply (𝕜 := ℂ) j (0 : BranchSpace)).hasFDerivAt
    have hMul : HasFDerivAt (fun x : BranchSpace => x i * x j) (0 : BranchSpace →L[ℂ] ℂ) 0 := by
      convert hi.fun_mul hj using 1
      ext v
      simp
    convert hMul.const_mul (Q.coeff d) using 1
    ext v
    simp
  simpa using HasFDerivAt.fun_sum hm

@[simp] theorem analyticCorrection_zero (D : Fin 4 → BranchPolynomial ℂ)
    (hD : ∀ i, (D i).IsHomogeneous 2) : analyticCorrection D 0 = 0 := by
  funext i
  unfold analyticCorrection
  rw [quadratic_eval_zero (D i) (hD i)]
  simp

theorem analyticCorrection_hasFDerivAt (D : Fin 4 → BranchPolynomial ℂ)
    (hD : ∀ i, (D i).IsHomogeneous 2) : HasFDerivAt (analyticCorrection D)
      (ContinuousLinearEquiv.refl ℂ BranchSpace : BranchSpace →L[ℂ] BranchSpace) 0 := by
  rw [hasFDerivAt_pi']
  intro i
  have h := (hasStrictFDerivAt_apply (𝕜 := ℂ) i (0 : BranchSpace)).hasFDerivAt
  simpa [analyticCorrection] using h.fun_add (quadratic_hasFDerivAt_zero (D i) (hD i))

theorem analyticAt_analyticCorrection (D : Fin 4 → BranchPolynomial ℂ) (x : BranchSpace) :
    AnalyticAt ℂ (analyticCorrection D) x := by
  have hCoord (i : Fin 4) : AnalyticAt ℂ (fun y : BranchSpace => y i) x := by
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i).analyticAt x
  apply AnalyticAt.pi
  intro i
  apply (hCoord i).add
  simpa using (AnalyticAt.aeval_mvPolynomial (f := fun y : BranchSpace => y) hCoord (D i))

/-- The geometric change of coordinates induces a local analytic
isomorphism, fixes the origin and has identity derivative there. -/
theorem analyticCorrection_localEquiv (D : Fin 4 → BranchPolynomial ℂ)
    (hD : ∀ i, (D i).IsHomogeneous 2) :
    ∃ U : OpenPartialHomeomorph BranchSpace BranchSpace,
      0 ∈ U.source ∧ 0 ∈ U.target ∧ (U : BranchSpace → BranchSpace) = analyticCorrection D ∧
        AnalyticAt ℂ (U.symm : BranchSpace → BranchSpace) 0 := by
  let hc : ContDiffAt ℂ ω (analyticCorrection D) 0 := (analyticAt_analyticCorrection D 0).contDiffAt
  let hd := analyticCorrection_hasFDerivAt D hD
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by decide
  let U := hc.toOpenPartialHomeomorph (analyticCorrection D) hd hn
  refine ⟨U, hc.mem_toOpenPartialHomeomorph_source hd hn, ?_, rfl, ?_⟩
  · simpa only [analyticCorrection_zero D hD] using hc.image_mem_toOpenPartialHomeomorph_target hd hn
  · change AnalyticAt ℂ (hc.localInverse hd hn) 0
    simpa only [analyticCorrection_zero D hD] using (hc.to_localInverse hd hn).analyticAt

#print axioms eval_branchCorrection
#print axioms analyticCorrection_hasFDerivAt
#print axioms analyticCorrection_localEquiv

end

end Mumford.CubicPlaneConfiguration
