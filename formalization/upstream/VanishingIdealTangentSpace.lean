import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-! The tangent constraint of a closed set can be tested against
local differentiable equations that vanish on the set. -/

namespace Mumford.Cubic

open Set Filter Function
open scoped Topology Manifold

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- At a point of a subset of a real manifold, take the common kernel
of the differentials of local functions vanishing on that subset. -/
def tangentOfVanishingIdeal (Y : Set M) (x : M) : Submodule ℝ (TangentSpace I x) where
  carrier := {v | ∀ f : M → ℂ, MDifferentiableAt I 𝓘(ℝ,ℂ) f x →
    (∀ᶠ y in 𝓝[Y] x, f y = 0) → mfderiv I 𝓘(ℝ,ℂ) f x v = 0}
  zero_mem' f _ _ := map_zero (mfderiv I 𝓘(ℝ,ℂ) f x)
  add_mem' hv hw f hf hY := by
    rw [map_add,hv f hf hY,hw f hf hY,add_zero]
  smul_mem' r x hx f hf hY := by
    rw [map_smul,hx f hf hY,smul_zero]

theorem tangentOfVanishingIdeal_apply {Y : Set M} {x : M} {v : TangentSpace I x}
    (hv : v ∈ tangentOfVanishingIdeal Y x) (f : M → ℂ)
    (hf : MDifferentiableAt I 𝓘(ℝ,ℂ) f x) (hY : ∀ᶠ y in 𝓝[Y] x, f y = 0) :
    mfderiv I 𝓘(ℝ,ℂ) f x v = 0 :=
  hv f hf hY

/-- Derivatives of curves lying locally in the subset annihilate its
local vanishing ideal. -/
theorem tangentOfVanishingIdeal_of_curve {Y : Set M}
    (γ : ℝ → M) (t : ℝ) (v : TangentSpace I (γ t))
    (hγ : HasMFDerivAt 𝓘(ℝ,ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight v))
    (hY : ∀ᶠ u in 𝓝 t, γ u ∈ Y) :
    v ∈ tangentOfVanishingIdeal Y (γ t) := by
  intro f hf hF
  have ht : Tendsto γ (𝓝 t) (𝓝[Y] (γ t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hγ.1,hY⟩
  have hf₀ : (f ∘ γ) =ᶠ[𝓝 t] fun _ => 0 := ht.eventually hF
  let D : ℝ →L[ℝ] ℂ := (mfderiv I 𝓘(ℝ,ℂ) f (γ t)) ∘L
    ((1 : ℝ →L[ℝ] ℝ).smulRight v)
  have hd : HasFDerivAt (f ∘ γ) D t :=
    hasMFDerivAt_iff_hasFDerivAt.mp (hf.hasMFDerivAt.comp t hγ)
  have hd₀ : HasFDerivAt (f ∘ γ) (0 : ℝ →L[ℝ] ℂ) t :=
    (hasFDerivAt_const (0 : ℂ) t).congr_of_eventuallyEq hf₀
  have he := hd.unique hd₀
  have hev : D (1 : ℝ) = 0 := congrArg (fun f : ℝ →L[ℝ] ℂ => f 1) he
  change mfderiv I 𝓘(ℝ,ℂ) f (γ t) ((1 : ℝ) • v) = 0 at hev
  simpa only [one_smul] using hev

/-- Prescribing the derivative of the parameter is an affine
constraint inside the tangent space. -/
theorem convex_horizontalVanishingTangent (Y : Set M) (x : M) (b : M → ℂ) (θ : ℂ) :
    Convex ℝ ({v | mfderiv I 𝓘(ℝ,ℂ) b x v = θ} ∩
      (tangentOfVanishingIdeal (I := I) Y x : Set (TangentSpace I x))) := by
  apply Convex.inter _ (Submodule.convex _)
  intro v hv w hw a d _ _ had
  change mfderiv I 𝓘(ℝ,ℂ) b x (a • v + d • w) = θ
  change mfderiv I 𝓘(ℝ,ℂ) b x v = θ at hv
  change mfderiv I 𝓘(ℝ,ℂ) b x w = θ at hw
  rw [map_add,map_smul,map_smul,hv,hw]
  change a • θ + d • θ = θ
  rw [← add_smul,had,one_smul]

#print axioms tangentOfVanishingIdeal_of_curve
#print axioms convex_horizontalVanishingTangent

end
end Mumford.Cubic
