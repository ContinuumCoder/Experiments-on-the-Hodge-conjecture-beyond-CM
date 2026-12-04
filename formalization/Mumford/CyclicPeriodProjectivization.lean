import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The derivative of a finite list of periods gives an open chart after
normalizing by one nonzero period if the line-corrected derivative is injective. -/

namespace Mumford.CyclicPeriodField

open Set Topology ContinuousLinearMap

noncomputable section

set_option backward.isDefEq.respectTransparency false

def normalizedPeriodRatios {n : ℕ} (F : (Fin n → ℂ) → Fin (n + 1) → ℂ) (x : Fin n → ℂ) (i : Fin n) : ℂ :=
  F x i.succ / F x 0

/-- At a nonzero coordinate, the derivative of the ratio chart is
invertible when derivative vectors proportional to the period vector
occur only in the zero source direction. -/
theorem normalizedPeriodRatios_strict_inverse {n : ℕ}
    (F : (Fin n → ℂ) → Fin (n + 1) → ℂ)
    (x₀ : Fin n → ℂ) (D : (Fin n → ℂ) →L[ℂ] (Fin (n + 1) → ℂ))
    (hF : HasStrictFDerivAt F D x₀) (h₀ : F x₀ 0 ≠ 0)
    (hLine : ∀ v c, (∀ i, D v i = c * F x₀ i) → v = 0) :
    ∃ G : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ), HasStrictFDerivAt (normalizedPeriodRatios F) G.toContinuousLinearMap x₀ := by
  let d (i : Fin (n+1)) := (ContinuousLinearMap.proj i).comp D
  let a := F x₀ 0
  let u := (-(a^2)⁻¹) • d 0
  let L := ContinuousLinearMap.pi (fun i : Fin n => (F x₀ i.succ) • u + a⁻¹ • d i.succ)
  have hD (i : Fin (n+1)) : HasStrictFDerivAt (fun x => F x i) (d i) x₀ :=
    (hasStrictFDerivAt_apply i (F x₀)).comp x₀ hF
  have hInv : HasStrictFDerivAt (fun x => (F x 0)⁻¹) u x₀ :=
    (hasStrictDerivAt_inv h₀).comp_hasStrictFDerivAt x₀ (hD 0)
  have hRat : HasStrictFDerivAt (normalizedPeriodRatios F) L x₀ := by
    apply hasStrictFDerivAt_pi.mpr
    intro i
    simpa only [normalizedPeriodRatios,div_eq_mul_inv,Pi.mul_def] using (hD i.succ).mul hInv
  have hzero (v : Fin n → ℂ) (hv : L v = 0) : v = 0 := by
    let c := D v 0 / a
    apply hLine v c
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change D v 0 = (D v 0 / a) * a
      exact (div_mul_cancel₀ _ h₀).symm
    · have hj := congrFun hv j
      change (F x₀ j.succ) * (-(a^2)⁻¹ * D v 0) + a⁻¹ * D v j.succ = 0 at hj
      change D v j.succ = (D v 0 / a) * F x₀ j.succ
      have ha : a ≠ 0 := h₀
      field_simp [ha] at hj ⊢
      linear_combination hj
  have hL : Function.Injective L := by
    intro v w h
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub,h,sub_self]
  let e := (LinearEquiv.ofInjectiveOfFinrankEq L.toLinearMap hL rfl).toContinuousLinearEquiv
  exact ⟨e,hRat⟩

/-- The ratio chart covers an open neighborhood using only parameters
in any specified open set containing the marked configuration. -/
theorem normalizedPeriodRatios_open_image {n : ℕ}
    (F : (Fin n → ℂ) → Fin (n + 1) → ℂ) (x₀ : Fin n → ℂ)
    (D : (Fin n → ℂ) →L[ℂ] (Fin (n + 1) → ℂ))
    (hF : HasStrictFDerivAt F D x₀) (h₀ : F x₀ 0 ≠ 0)
    (hLine : ∀ v c, (∀ i, D v i = c * F x₀ i) → v = 0)
    (W : Set (Fin n → ℂ)) (hW : IsOpen W) (hx₀ : x₀ ∈ W) :
    ∃ U : Set (Fin n → ℂ), IsOpen U ∧ normalizedPeriodRatios F x₀ ∈ U ∧
      U ⊆ normalizedPeriodRatios F '' (W ∩ {x | F x 0 ≠ 0}) := by
  obtain ⟨G,hG⟩ := normalizedPeriodRatios_strict_inverse F x₀ D hF h₀ hLine
  let e := hG.toOpenPartialHomeomorph (normalizedPeriodRatios F)
  have hx : x₀ ∈ e.source := hG.mem_toOpenPartialHomeomorph_source
  have hCont : ContinuousAt (fun x => F x 0) x₀ := (continuous_apply 0).continuousAt.comp hF.continuousAt
  have hN : {x | F x 0 ≠ 0} ∈ 𝓝 x₀ := hCont.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds h₀)
  obtain ⟨N,hN₀,hNopen,hxN⟩ := mem_nhds_iff.mp hN
  let V := W ∩ N ∩ e.source
  have hV : IsOpen V := (hW.inter hNopen).inter e.open_source
  refine ⟨e '' V,e.isOpen_image_of_subset_source hV inter_subset_right,⟨x₀,⟨⟨hx₀,hxN⟩,hx⟩,rfl⟩,?_⟩
  rintro _ ⟨x,⟨⟨hxW,hxN'⟩,_⟩,rfl⟩
  exact ⟨x,⟨hxW,hN₀ hxN'⟩,rfl⟩

#print axioms normalizedPeriodRatios_strict_inverse
#print axioms normalizedPeriodRatios_open_image

end

end Mumford.CyclicPeriodField
