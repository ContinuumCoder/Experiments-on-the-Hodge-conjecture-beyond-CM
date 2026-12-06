import MumfordUpstream.RelativeNewtonLiftRegularity
import Mathlib.Analysis.Calculus.MeanValue

/-! Integral curves of the Newton lift preserve the hypersurface and
move at the prescribed constant speed in the base. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set MvPolynomial

noncomputable section
set_option maxHeartbeats 1700000

variable {ι : Type*} [Fintype ι]

/-- The lifted trajectory translates along the base and keeps the
value of the hypersurface equation constant. -/
theorem relativeNewton_trajectory_preserves_equation
    (P : MvPolynomial ι (Polynomial ℂ)) (θ : ℂ) (γ : ℝ → ℂ × (ι → ℂ))
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hD : ∀ t ∈ Ioo a b,
      HasDerivAt γ (θ,relativeNewtonHorizontalFibreVector P θ (γ t)) t)
    (hG : ∀ t ∈ Ioo a b, relativeNewtonFibreGradient P (γ t) ≠ 0) :
    ∀ t ∈ Ioo a b, (γ t).1 = (γ t₀).1 + (t - t₀) • θ ∧
      parameterPolynomialEquation P (γ t) = parameterPolynomialEquation P (γ t₀) := by
  let s := Ioo a b
  let p (t : ℝ) := (γ t).1
  let q (t : ℝ) := (γ t₀).1 + (t - t₀) • θ
  let F := parameterPolynomialEquation P ∘ γ
  have hp (t : ℝ) (ht : t ∈ s) : HasDerivAt p θ t :=
    ((ContinuousLinearMap.fst ℝ ℂ (ι → ℂ)).hasFDerivAt.comp_hasDerivAt t (hD t ht))
  have hq (t : ℝ) : HasDerivAt q θ t := by
    have h := ((hasDerivAt_id t).sub_const t₀).smul_const θ
    simpa only [q,id_eq,one_smul] using h.const_add (γ t₀).1
  have hF (t : ℝ) (ht : t ∈ s) : HasDerivAt F 0 t := by
    have hf := ((parameterPolynomialEquation_contDiff P).differentiable (by norm_num)
      (γ t)).hasFDerivAt.restrictScalars ℝ
    have he := hf.comp_hasDerivAt t (hD t ht)
    exact he.congr_deriv (relativeNewton_horizontalVector_tangent P θ (γ t) (hG t ht))
  have hP : EqOn p q s := isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo a b).isPreconnected
    (fun t ht => (hp t ht).differentiableAt.differentiableWithinAt)
    (fun t _ => (hq t).differentiableAt.differentiableWithinAt)
    (fun t ht => ((hp t ht).deriv).trans ((hq t).deriv).symm)
    ht₀ (by simp [p,q])
  intro t ht
  refine ⟨hP ht,?_⟩
  exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo a b).isPreconnected
    (fun u hu => (hF u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hF u hu).deriv) ht ht₀

#print axioms relativeNewton_trajectory_preserves_equation

end
end MumfordUpstream.CubicAmbientTopology
