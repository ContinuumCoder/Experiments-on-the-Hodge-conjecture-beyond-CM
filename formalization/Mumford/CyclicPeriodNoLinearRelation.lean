import Mumford.CyclicPeriodProjectivization
import Mathlib.Algebra.BigOperators.Field

/-! An open set of period ratios rules out a fixed linear relation
among the six transported periods. -/

namespace Mumford.CyclicPeriodField

open Filter Set Topology ContinuousLinearMap

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Any homogeneous linear relation valid on all nonzero representatives
of an open ratio chart has zero coefficients. -/
theorem no_fixed_linearRelation_of_open_periodRatios {E : Type*} {n : ℕ}
    (F : E → Fin (n+1) → ℂ) (V : Set E) (U : Set (Fin n → ℂ)) (hU : IsOpen U) (hU₀ : U.Nonempty)
    (hImage : U ⊆ (fun x i : _ => F x i.succ / F x 0) '' (V ∩ {x | F x 0 ≠ 0}))
    (c : Fin (n+1) → ℂ) (h : ∀ x ∈ V, ∑ i, c i * F x i = 0) : c = 0 := by
  classical
  let L : (Fin n → ℂ) →L[ℂ] ℂ := ∑ i : Fin n, c i.succ • ContinuousLinearMap.proj i
  let f (y : Fin n → ℂ) := c 0 + L y
  have hFzero (y : Fin n → ℂ) (hy : y ∈ U) : f y = 0 := by
    obtain ⟨x,⟨hx,hx₀⟩,rfl⟩ := hImage hy
    have hEq := h x hx
    rw [Fin.sum_univ_succ] at hEq
    have hDiv := congrArg (fun a : ℂ => a / F x 0) hEq
    dsimp only [f,L]
    simp only [sum_apply,smul_apply,proj_apply,smul_eq_mul]
    have hn : F x 0 ≠ 0 := hx₀
    simpa only [add_div,Finset.sum_div,mul_div_assoc,div_self hn,mul_one,zero_div] using hDiv
  obtain ⟨y₀,hy₀⟩ := hU₀
  have hD : HasFDerivAt f L y₀ := L.hasFDerivAt.const_add _
  have hG : f =ᶠ[𝓝 y₀] fun _ => 0 := Filter.Eventually.mono (hU.mem_nhds hy₀) (fun y hy => hFzero y hy)
  have hL : L = 0 := hD.unique ((hasFDerivAt_const (c := (0 : ℂ)) y₀).congr_of_eventuallyEq hG)
  have hc (j : Fin n) : c j.succ = 0 := by
    have hEval := congrArg (fun M : (Fin n → ℂ) →L[ℂ] ℂ => M (Pi.single j 1)) hL
    simpa [L,sum_apply,Pi.single_apply] using hEval
  funext i
  refine Fin.cases ?_ (fun j => hc j) i
  simpa [f,L,sum_apply,hc] using hFzero y₀ hy₀

#print axioms no_fixed_linearRelation_of_open_periodRatios

end

end Mumford.CyclicPeriodField
