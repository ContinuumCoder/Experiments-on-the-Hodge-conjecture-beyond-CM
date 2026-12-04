import Mumford.CubicLocalNormalForm
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! A regular complex polynomial hypersurface admits an analytic normal coordinate. -/

namespace MumfordUpstream.CubicAnalyticJets

open MvPolynomial
open Mumford.Cubic
open scoped ContDiff

noncomputable section

private theorem contDiff_eval_polynomial {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    ContDiff ℂ ω (fun v : Fin n → ℂ => eval v p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (contDiff_const : ContDiff ℂ ω (fun _ : Fin n → ℂ => c))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have hi : ContDiff ℂ ω (fun v : Fin n → ℂ => v i) := by
      first
      | exact contDiff_apply ℂ (fun _ : Fin n => ℂ) i
      | exact contDiff_apply ℂ ℂ i
    rw [show (fun v => eval v (p * X i)) = (fun v => eval v p * v i) by
      funext v
      rw [map_mul, eval_X]]
    exact hp.mul hi

theorem fderiv_eval_apply_finCoordinate {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) (i : Fin n) :
    fderiv ℂ (fun v => eval v p) x (Pi.single i 1) = eval x (pderiv i p) := by
  obtain ⟨L,hL,hLi⟩ := exists_strictDerivative_eval p x
  rw [hL.hasFDerivAt.fderiv, hLi]

theorem fderiv_eval_eq_zero_iff {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    fderiv ℂ (fun v => eval v p) x = 0 ↔ ∀ i, eval x (pderiv i p) = 0 := by
  constructor
  · intro h i
    rw [← fderiv_eval_apply_finCoordinate, h, zero_apply]
  · intro h
    apply ContinuousLinearMap.ext
    intro y
    have hy : (∑ i, y i • Pi.single i (1 : ℂ)) = y := by
      funext j
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [← hy, map_sum, zero_apply]
    have hd (i : Fin n) : fderiv ℂ (fun v => eval v p) x (Pi.single i 1) = 0 :=
      (fderiv_eval_apply_finCoordinate p x i).trans (h i)
    simp [hd]

theorem polynomial_regular_level_chart {n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    (x : Fin n → ℂ) (i : Fin n) (hi : eval x (pderiv i p) ≠ 0) :
    ∃ V : OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ),
      x ∈ V.source ∧ (∀ y, V y i = eval y p) ∧ AnalyticAt ℂ (V.symm : (Fin n → ℂ) → Fin n → ℂ) (V x) := by
  obtain ⟨L,hL,hLi⟩ := exists_strictDerivative_eval p x
  obtain ⟨E,hDeriv⟩ := replaceCoordinate_hasStrictFDerivAt x i hL ((hLi i).symm ▸ hi)
  let F := replaceCoordinate i (fun v => eval v p)
  have hF : ContDiff ℂ ω F := by
    rw [contDiff_pi]
    intro j
    by_cases h : j = i
    · simpa only [F, replaceCoordinate, ite_eq_left h] using contDiff_eval_polynomial p
    · have hcoord : (fun v => F v j) = (fun v => v j) := by
        funext v
        simp only [F, replaceCoordinate, ite_eq_right h]
      rw [hcoord]
      first
      | exact contDiff_apply ℂ (fun _ : Fin n => ℂ) j
      | exact contDiff_apply ℂ ℂ j
  let hAt : ContDiffAt ℂ ω F x := hF.contDiffAt
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by decide
  let V := hAt.toOpenPartialHomeomorph F hDeriv.hasFDerivAt hω
  refine ⟨V, hAt.mem_toOpenPartialHomeomorph_source hDeriv.hasFDerivAt hω, ?_, ?_⟩
  · intro y
    change F y i = _
    simp [F, replaceCoordinate]
  · change AnalyticAt ℂ (hAt.localInverse hDeriv.hasFDerivAt hω) (F x)
    exact (hAt.to_localInverse hDeriv.hasFDerivAt hω).analyticAt

#print axioms polynomial_regular_level_chart

end

end MumfordUpstream.CubicAnalyticJets
