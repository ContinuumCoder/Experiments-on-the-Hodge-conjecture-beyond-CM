import Mumford.CubicNewtonVertices
import Mumford.NewtonAnalyticIsolation

/-! # No coalescence for convergent corrected cubic charts -/

namespace Mumford.Cubic

open Filter Set MvPolynomial
open scoped Topology Polynomial

noncomputable section

set_option maxHeartbeats 1200000

private def polynomialWithSupport (A : Finset (NewtonVariable →₀ ℕ)) : MvPolynomial NewtonVariable ℂ :=
  ∑ a ∈ A, monomial a 1

private theorem polynomialWithSupport_support (A : Finset (NewtonVariable →₀ ℕ)) :
    (polynomialWithSupport A).support = A := by
  classical
  ext a
  rw [mem_support_iff]
  simp [polynomialWithSupport, coeff_monomial]

/-- A convergent sequence of the corrected cubic polynomials cannot have
extra critical points approaching either prescribed origin. The common
finite support can be any finite bound for the degrees in the sequence.
The six vertices and the high-degree tail canonically remove from that
support all weights smaller than the limiting Newton boundary. -/
theorem normalized_moving_polynomials_no_coalescence
    (κ δ : Option ℕ → ℂ) (q : Option ℕ → NewtonAxis → ℂ[X])
    (G : Option ℕ → MvPolynomial NewtonVariable ℂ)
    (hκ : ∀ j, κ j ≠ 0) (hTest : ∀ j, QuarticFaceTests (δ j) (q j))
    (hG : ∀ j, ∀ d ∈ (G j).support, d .z = 0 ∧ 5 ≤ ∑ i, d i)
    (A : Finset (NewtonVariable →₀ ℕ))
    (hA : ∀ j, (normalizedLocalPolynomial (κ j) (δ j) (q j) + G j).support ⊆ A)
    (hcoeff : ∀ d, Tendsto
      (fun n => (normalizedLocalPolynomial (κ (some n)) (δ (some n)) (q (some n)) + G (some n)).coeff d)
      atTop (𝓝 ((normalizedLocalPolynomial (κ none) (δ none) (q none) + G none).coeff d)))
    (x : ℕ → NewtonVariable → ℂ) (hx : Tendsto x atTop (𝓝 0))
    (hcrit : ∀ᶠ n in atTop, x n ≠ 0 ∧ ∀ i, eval (x n) (pderiv i
      (normalizedLocalPolynomial (κ (some n)) (δ (some n)) (q (some n)) + G (some n))) = 0) : False := by
  classical
  let E (j : Option ℕ) := normalizedLocalPolynomial (κ j) (δ j) (q j) + G j
  let support := A.filter fun d => ∀ (w : NewtonVariable → ℝ), (∀ i, 0 < w i) → newtonMinimum w ≤ Finsupp.weight w d
  let s := polynomialWithSupport support
  have hs : s.support = support := polynomialWithSupport_support _
  have hsE (j : Option ℕ) : (E j).support ⊆ s.support := by
    rw [hs]
    intro d hd
    apply Finset.mem_filter.mpr
    exact ⟨hA j hd, fun w hw => (normalized_with_remainder_support_minimum hw _ _ _
      (hκ j) (hTest j) (G j) (hG j)).1 d hd⟩
  have hConvenient (i : NewtonVariable) : ∃ n : ℕ, Finsupp.single i n ∈ s.support := by
    refine ⟨axisVertexDegree i, hsE none (mem_support_iff.mpr ?_)⟩
    change (normalizedLocalPolynomial (κ none) (δ none) (q none) + G none).coeff _ ≠ 0
    rw [normalized_with_remainder_axis_coefficient _ _ _ _ (hG none) i]
    exact axisVertexCoefficient_ne_zero (hTest none) i
  have hmin (w : NewtonVariable → ℝ) (hw : ∀ i, 0 < w i) :
      ∃ a ∈ (E none).support, ∀ b ∈ s.support, Finsupp.weight w a ≤ Finsupp.weight w b := by
    obtain ⟨a,ha,hwa⟩ := (normalized_with_remainder_support_minimum hw _ _ _
      (hκ none) (hTest none) (G none) (hG none)).2
    refine ⟨a,ha,?_⟩
    intro b hb
    rw [hwa]
    rw [hs] at hb
    exact (Finset.mem_filter.mp hb).2 w hw
  obtain ⟨N,hN⟩ := eventually_atTop.mp hcrit
  let shift (n : ℕ) := n + N
  have ht : Tendsto shift atTop atTop := tendsto_add_atTop_nat N
  have hh (n : ℕ) := hN (shift n) (by dsimp only [shift]; omega)
  refine no_coalescence_critical_of_newton_limits s (E none) (hsE none) hConvenient hmin ?_
    (fun n => E (some (shift n))) (fun n => hsE (some (shift n))) (fun d => (hcoeff d).comp ht)
    (x ∘ shift) (hx.comp ht) (fun n => (hh n).1) (fun n => (hh n).2)
  intro w hw a ha hm y hy
  obtain ⟨hl,b,hb,hwB⟩ := normalized_with_remainder_support_minimum hw _ _ _
    (hκ none) (hTest none) (G none) (hG none)
  have hwA : Finsupp.weight w a = newtonMinimum w := le_antisymm (hwB ▸ hm b hb) (hl a ha)
  rw [hwA]
  change ∃ i, eval y (pderiv i (weightedHomogeneousComponent w (newtonMinimum w)
    (normalizedLocalPolynomial (κ none) (δ none) (q none) + G none))) ≠ 0
  rw [initial_normalizedLocalPolynomial_add_high_degree (newtonMinimum_supporting hw) _ _ _ _ (hG none)]
  exact compactInitialFace_has_nonzero_partial (hκ none) (hTest none) (newtonMinimum_supporting hw) y hy

#print axioms normalized_moving_polynomials_no_coalescence

end

end Mumford.Cubic
