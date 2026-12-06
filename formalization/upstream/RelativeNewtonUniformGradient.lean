import MumfordUpstream.RelativeNewtonSecantEstimate
import MumfordUpstream.NewtonGradientSequenceBound

/-! A uniform lower bound in a neighbourhood of a marked section
allows division by the fibre gradient in horizontal vector fields. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial Mumford.Cubic Filter Set
open scoped Topology

noncomputable section
set_option maxHeartbeats 3000000

variable {ι : Type*} [Fintype ι]

/-- The fibre gradient controls the monomial scale uniformly in both
the base and fibre directions. -/
theorem relativeNewton_fibre_gradient_lower_bound
    (P : MvPolynomial ι (Polynomial ℂ)) {S : Set ℂ} (hS : IsOpen S)
    (h : ConvenientFixedNewtonFamily S P) {c : ℂ} (hc : c ∈ S) :
    ∃ (r κ : ℝ), 0 < r ∧ 0 < κ ∧
      ∀ (b : ℂ) (x : ι → ℂ), b ∈ S → ‖b - c‖ + ‖x‖ < r → x ≠ 0 →
        κ * monomialScale (parameterSupport P) x ≤
          ‖x‖ * ‖fun i => eval x (pderiv i (P.map (Polynomial.evalRingHom b)))‖ := by
  classical
  let Q := parameterSupport P
  let f (b : ℂ) := P.map (Polynomial.evalRingHom b)
  by_contra hfail
  push Not at hfail
  let δ (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ₀ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose b x hb hNear hx₀ hSmall using fun n => hfail (δ n) (δ n) (hδ n) (hδ n)
  have hb₀ : Tendsto b atTop (𝓝 c) := by
    rw [← tendsto_sub_nhds_zero_iff]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
      have := hNear n
      linarith [norm_nonneg (x n)]) hδ₀
  have hx : Tendsto x atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
      have := hNear n
      linarith [norm_nonneg (b n - c)]) hδ₀
  have hScale (y : ι → ℂ) (hy : y ≠ 0) : 0 < monomialScale Q y :=
    parameterSupport_scale_pos P hc h hy
  have hCoeff (a : ι →₀ ℕ) : Tendsto (fun n => (f (b n)).coeff a) atTop (𝓝 ((f c).coeff a)) := by
    simp only [f,coeff_map]
    change Tendsto (fun n => (P.coeff a).eval (b n)) atTop (𝓝 ((P.coeff a).eval c))
    exact ((P.coeff a).continuous.tendsto c).comp hb₀
  apply no_vanishing_normalizedLogPartials Q (f c) (specialize_support_le P c)
    (fixedNewton_minimizes_totalSupport P hS hc h) (fixedNewton_face_nondegenerate P hc h)
    (f ∘ b) (fun n => specialize_support_le P (b n)) hCoeff x hx hScale hx₀
  intro i
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hδ₀
  have hs := hScale (x n) (hx₀ n)
  have hbound : ‖x n i‖ * ‖eval (x n) (pderiv i (f (b n)))‖ ≤
      ‖x n‖ * ‖fun j => eval (x n) (pderiv j (f (b n)))‖ :=
    mul_le_mul (norm_le_pi_norm (x n) i) (norm_le_pi_norm (fun j => eval (x n) (pderiv j (f (b n)))) i)
      (norm_nonneg _) (norm_nonneg _)
  simp only [normalizedLogPartial,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  exact (div_le_iff₀ hs).2 (hbound.trans (hSmall n).le)

#print axioms relativeNewton_fibre_gradient_lower_bound

end
end MumfordUpstream.CubicAmbientTopology
