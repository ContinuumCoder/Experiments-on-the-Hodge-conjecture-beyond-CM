import MumfordUpstream.CubicSphereBoxCube
import MumfordUpstream.CubicSphereBoxScalarPeriod

/-! Exact radius radial residue of a double pole on the compact tube. -/

namespace MumfordUpstream.CubicWeightedPoleChart

open Complex Metric Polynomial Set
open Mumford.Cubic
open MumfordUpstream.CubicFacetPoleResidues

noncomputable section

def pullbackRadialPolynomial (w : NewtonVariable → ℕ)
    (v : NewtonVariable → ℂ) (F : MvPolynomial NewtonVariable ℂ) : ℂ[X] :=
  F.eval₂ C (fun i => X ^ w i * C (v i))

theorem pullbackRadialPolynomial_eval (w : NewtonVariable → ℕ)
    (v : NewtonVariable → ℂ) (F : MvPolynomial NewtonVariable ℂ) (s : ℂ) :
    (pullbackRadialPolynomial w v F).eval s = MvPolynomial.eval (fun i => s ^ w i * v i) F := by
  rw [pullbackRadialPolynomial, MvPolynomial.eval₂_eq', MvPolynomial.eval_eq', Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [← Polynomial.coe_evalRingHom, map_mul, map_prod, map_pow]
  simp [Polynomial.coe_evalRingHom]

/-- At a selected uniformly permitted circle radius, the integral of the
actual radial Jacobian and double pole discards all higher terms. -/
theorem circleIntegral_radial_doublePole
    (F N : MvPolynomial NewtonVariable ℂ)
    (hF : ∀ d ∈ F.support, 4 ≤ Finsupp.weight firstCompactFacetWeight d)
    (hN : ∀ d ∈ N.support, 1 ≤ Finsupp.weight firstCompactFacetWeight d)
    (v : NewtonVariable → ℂ) {η : ℝ} (hη : 0 < η)
    (hFace : MvPolynomial.eval v (MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 4 F) ≠ 0)
    (hDisk : ∀ s ∈ closedBall (0 : ℂ) η, s ≠ 0 →
      MvPolynomial.eval (fun i => s ^ firstCompactFacetWeight i * v i) F ≠ 0) :
    (∮ s in C(0, η), s^6 *
      MvPolynomial.eval (fun i => s ^ firstCompactFacetWeight i * v i) N /
      (MvPolynomial.eval (fun i => s ^ firstCompactFacetWeight i * v i) F)^2) =
      boxCircleSpeed *
        (MvPolynomial.eval v (MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 1 N) /
          (MvPolynomial.eval v (MvPolynomial.weightedHomogeneousComponent firstCompactFacetWeight 4 F))^2) := by
  let w := firstCompactFacetWeight
  let P := weightedChartQuotient w 4 v F
  let Q := weightedChartQuotient w 1 v N
  obtain ⟨hFP,hP⟩ := weightedChartQuotient_spec w 4 v F hF
  obtain ⟨hNQ,hQ⟩ := weightedChartQuotient_spec w 1 v N hN
  have hF' (s : ℂ) : MvPolynomial.eval (fun i => s ^ w i * v i) F = s^4 * P.eval s := by
    rw [← pullbackRadialPolynomial_eval, pullbackRadialPolynomial, hFP, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X]
  have hN' (s : ℂ) : MvPolynomial.eval (fun i => s ^ w i * v i) N = s * Q.eval s := by
    rw [← pullbackRadialPolynomial_eval, pullbackRadialPolynomial, hNQ, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, pow_one]
  have hP' (s : ℂ) (hs : s ∈ closedBall 0 η) : P.eval s ≠ 0 := by
    by_cases h : s = 0
    · rw [h,hP]
      exact hFace
    · exact right_ne_zero_of_mul ((hF' s).symm ▸ hDisk s hs h)
  let U (s : ℂ) := Q.eval s / (P.eval s)^2
  have hU : DifferentiableOn ℂ U (closedBall 0 η) :=
    fun s hs => (Q.differentiable.differentiableAt.div (P.differentiable.differentiableAt.pow 2)
      (pow_ne_zero _ (hP' s hs))).differentiableWithinAt
  have hI := hU.circleIntegral_sub_inv_smul (mem_ball_self hη : (0 : ℂ) ∈ ball 0 η)
  calc
    _ = ∮ s in C(0, η), (s - 0)⁻¹ • U s := by
      apply circleIntegral.integral_congr hη.le
      intro s hs
      dsimp only
      have he := mem_sphere_zero_iff_norm.mp hs
      have hz : s ≠ 0 := by
        intro h
        rw [h,norm_zero] at he
        exact (ne_of_gt hη) he.symm
      change s^6 * MvPolynomial.eval (fun i => s ^ w i * v i) N /
          (MvPolynomial.eval (fun i => s ^ w i * v i) F)^2 = _
      rw [hN',hF']
      simp only [U, sub_zero, smul_eq_mul]
      field_simp [hz, hP' s (sphere_subset_closedBall hs)]
      <;> ring
    _ = _ := by
      change Q.eval 0 = _ at hQ
      change P.eval 0 = _ at hP
      simpa [boxCircleSpeed, smul_eq_mul, U, hP, hQ] using hI

#print axioms circleIntegral_radial_doublePole

end
end MumfordUpstream.CubicWeightedPoleChart
