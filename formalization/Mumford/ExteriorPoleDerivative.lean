import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! # Clearing the denominator of the differential of a simple pole -/

namespace Mumford

open ContinuousAlternatingMap ContinuousLinearMap

noncomputable section

variable {𝕜 K E : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField K] [NormedAlgebra 𝕜 K]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {n : ℕ} {x : E} {f : E → K} {ω : E → E [⋀^Fin n]→L[𝕜] K}

private def alternateLinear : (E →L[𝕜] (E [⋀^Fin n]→L[𝕜] K)) →ₗ[K] E [⋀^Fin (n + 1)]→L[𝕜] K where
  toFun := alternatizeUncurryFin
  map_add' := alternatizeUncurryFin_add
  map_smul' := alternatizeUncurryFin_smul

theorem fderiv_inverse_apply (hf : DifferentiableAt 𝕜 f x) (hx : f x ≠ 0) (v : E) :
    fderiv 𝕜 (fun y => (f y)⁻¹) x v = -(f x)⁻¹ ^ 2 * (fderiv 𝕜 f x v) := by
  rw [show (fun y => (f y)⁻¹) = Inv.inv ∘ f from rfl,
    fderiv_comp x (differentiableAt_inv hx) hf, ContinuousLinearMap.comp_apply, fderiv_inv' hx]
  simp only [_root_.neg_apply, mulLeftRight_apply, pow_two]
  ring

private theorem fderiv_simplePoleCleared (hf : DifferentiableAt 𝕜 f x) (hω : DifferentiableAt 𝕜 ω x)
    (hx : f x ≠ 0) :
    f x ^ 2 • fderiv 𝕜 (fun y => (f y)⁻¹ • ω y) x =
      (2 * f x) • fderiv 𝕜 ω x - fderiv 𝕜 (fun y => f y • ω y) x := by
  have hi : DifferentiableAt 𝕜 (fun y => (f y)⁻¹) x := (differentiableAt_inv hx).comp x hf
  rw [fderiv_fun_smul hi hω, fderiv_fun_smul hf hω]
  apply ContinuousLinearMap.ext
  intro v
  simp only [_root_.smul_apply, _root_.add_apply, _root_.sub_apply,
    ContinuousLinearMap.smulRight_apply, fderiv_inverse_apply hf hx]
  have h₁ : f x ^ 2 * (f x)⁻¹ = f x := by field_simp
  have h₂ : f x ^ 2 * (-(f x)⁻¹ ^ 2 * fderiv 𝕜 f x v) = -(fderiv 𝕜 f x v) := by field_simp
  rw [smul_add, smul_smul, smul_smul, h₁, h₂]
  module

set_option maxHeartbeats 2000000 in
/-- On the complement, the differential of a simple pole has the indicated
cleared numerator. Both sides use Mathlib's exterior derivative. -/
theorem extDeriv_simplePoleCleared (hf : DifferentiableAt 𝕜 f x) (hω : DifferentiableAt 𝕜 ω x)
    (hx : f x ≠ 0) :
    f x ^ 2 • extDeriv (fun y => (f y)⁻¹ • ω y) x =
      (2 * f x) • extDeriv ω x - extDeriv (fun y => f y • ω y) x := by
  simp only [extDeriv, ← alternatizeUncurryFin_smul]
  rw [fderiv_simplePoleCleared hf hω hx]
  let A := alternatizeUncurryFinCLM 𝕜 E K (n := n)
  let D₀ := (2 * f x) • fderiv 𝕜 ω x
  let D₁ := fderiv 𝕜 (fun y => f y • ω y) x
  change A (D₀ - D₁) = A D₀ - A D₁
  exact _root_.map_sub A D₀ D₁

/-- The cleared numerator vanishes at a singular point of the equation. -/
theorem extDeriv_simplePoleNumerator_singular (hf : DifferentiableAt 𝕜 f x) (hω : DifferentiableAt 𝕜 ω x)
    (hx : f x = 0) (hd : fderiv 𝕜 f x = 0) :
    (2 * f x) • extDeriv ω x - extDeriv (fun y => f y • ω y) x = 0 := by
  change (2 * f x) • alternateLinear (fderiv 𝕜 ω x) - alternateLinear (fderiv 𝕜 (fun y => f y • ω y) x) = 0
  simp [fderiv_fun_smul hf hω, hx, hd]
  ext1 v
  change (0 : K) * _ = 0
  exact zero_mul _

#print axioms extDeriv_simplePoleCleared
#print axioms extDeriv_simplePoleNumerator_singular

end

end Mumford
