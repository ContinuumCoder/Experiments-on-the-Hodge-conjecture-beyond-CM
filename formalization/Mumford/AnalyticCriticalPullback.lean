import Mumford.CubicLocalNormalForm

/-! # Pullback of an isolated critical point by analytic coordinates -/

namespace Mumford.Cubic

open MvPolynomial Filter
open scoped Topology Classical

noncomputable section

set_option maxHeartbeats 900000

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Evaluate the complex derivative of a polynomial on the coordinate vector. -/
theorem fderiv_eval_apply_single (f : MvPolynomial ι ℂ) (x : ι → ℂ) (i : ι) :
    fderiv ℂ (fun y => eval y f) x (Pi.single i 1) = eval x (pderiv i f) := by
  classical
  obtain ⟨L,hL,hLi⟩ := exists_strictDerivative_eval f x
  rw [hL.hasFDerivAt.fderiv, hLi]

/-- Vanishing of the coordinate partials gives zero complex derivative. -/
theorem eval_hasFDerivAt_zero_of_partials (f : MvPolynomial ι ℂ) (x : ι → ℂ)
    (h : ∀ i, eval x (pderiv i f) = 0) :
    HasFDerivAt (fun y => eval y f) (0 : (ι → ℂ) →L[ℂ] ℂ) x := by
  classical
  obtain ⟨L,hL,hLi⟩ := exists_strictDerivative_eval f x
  have hz : L = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    have hy : (∑ i, y i • Pi.single i (1 : ℂ)) = y := by
      funext j
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [← hy, map_sum]
    simp [hLi, h]
  rw [← hz]
  exact hL.hasFDerivAt

/-- Vanishing of the original polynomial gradient is preserved under a
differentiable pullback agreeing with the new polynomial near the point. -/
theorem partials_zero_of_local_eval_comp
    (f : MvPolynomial ι ℂ) (g : MvPolynomial κ ℂ)
    (e : (κ → ℂ) → (ι → ℂ)) (y : κ → ℂ) (hdiff : DifferentiableAt ℂ e y)
    (hpull : (fun z => eval (e z) f) =ᶠ[𝓝 y] (fun z => eval z g))
    (hcrit : ∀ i, eval (e y) (pderiv i f) = 0) : ∀ i, eval y (pderiv i g) = 0 := by
  have hf := eval_hasFDerivAt_zero_of_partials f (e y) hcrit
  have h := hf.comp y hdiff.hasFDerivAt
  rw [ContinuousLinearMap.zero_comp] at h
  have hcomp : HasFDerivAt (fun z => eval (e z) f) (0 : (κ → ℂ) →L[ℂ] ℂ) y := h
  have hg := hcomp.congr_of_eventuallyEq hpull.symm
  intro i
  rw [← fderiv_eval_apply_single, hg.fderiv, zero_apply]

/-- A local change of coordinates carries an isolated critical point of
the pullback equation to an isolated critical point of the original
equation. The equations may be compared on a neighborhood only. -/
theorem eventually_only_origin_critical_of_pullback
    (f : MvPolynomial ι ℂ) (g : MvPolynomial κ ℂ)
    (e : OpenPartialHomeomorph (κ → ℂ) (ι → ℂ)) (hsource : 0 ∈ e.source) (hzero : e 0 = 0)
    (hdiff : Differentiable ℂ e)
    (hpull : (fun y => eval (e y) f) =ᶠ[𝓝 (0 : κ → ℂ)] (fun y => eval y g))
    (hiso : ∀ᶠ y in 𝓝 (0 : κ → ℂ), (∀ i, eval y (pderiv i g) = 0) → y = 0) :
    ∀ᶠ x in 𝓝 (0 : ι → ℂ), (∀ i, eval x (pderiv i f) = 0) → x = 0 := by
  classical
  have htarget : (0 : ι → ℂ) ∈ e.target := hzero ▸ e.map_source hsource
  have hInv : e.symm 0 = 0 := hzero ▸ e.left_inv hsource
  have hT : Tendsto e.symm (𝓝 (0 : ι → ℂ)) (𝓝 (0 : κ → ℂ)) := by
    have h := (e.continuousAt_symm htarget).tendsto
    rw [hInv] at h
    exact h
  obtain ⟨S,hS,hOpen,h₀⟩ := eventually_nhds_iff.mp hpull
  filter_upwards [e.open_target.mem_nhds htarget, hT.eventually (hOpen.mem_nhds h₀), hT.eventually hiso] with x hx hy hh hcrit
  let y := e.symm x
  have hy_eq : e y = x := e.right_inv hx
  have hmem : ∀ᶠ q in 𝓝 y, q ∈ S := hOpen.mem_nhds hy
  have hfunc : (fun y => eval (e y) f) =ᶠ[𝓝 y] (fun y => eval y g) := hmem.mono hS
  have hcrit' := partials_zero_of_local_eval_comp f g e y (hdiff y) hfunc (hy_eq.symm ▸ hcrit)
  have hy₀ : y = 0 := hh hcrit'
  rw [← hy_eq, hy₀, hzero]

#print axioms fderiv_eval_apply_single
#print axioms partials_zero_of_local_eval_comp
#print axioms eventually_only_origin_critical_of_pullback

end

end Mumford.Cubic
