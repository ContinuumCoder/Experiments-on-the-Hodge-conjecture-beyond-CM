import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Uniqueness on an interval needs local smoothness only along
the actual trajectories. -/

namespace Mumford.Cubic

open Filter Set
open scoped Topology NNReal

noncomputable section
set_option maxHeartbeats 1800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem autonomousSolutions_eqOn_of_local_smoothness
    (v : E → E) (f g : ℝ → E) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (v (f t)) t)
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g (v (g t)) t)
    (hV : ∀ t ∈ Ioo a b, ContDiffAt ℝ 1 v (f t))
    (hEq : f t₀ = g t₀) : EqOn f g (Ioo a b) := by
  let I := Ioo a b
  let K : Set I := {t | f t.val = g t.val}
  have hcF : ContinuousOn f I := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hcG : ContinuousOn g I := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hClosed : IsClosed K := isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hcF)
    (continuousOn_iff_continuous_domRestrict.mp hcG)
  have hOpen : IsOpen K := by
    apply isOpen_iff_mem_nhds.2
    intro t ht
    have h₀ : f t.val = g t.val := ht
    obtain ⟨L,U,hU,hL⟩ := (hV t.val t.property).exists_lipschitzOnWith
    have hI : I ∈ 𝓝 t.val := isOpen_Ioo.mem_nhds t.property
    have hF : ∀ᶠ u in 𝓝 t.val, HasDerivAt f (v (f u)) u ∧ f u ∈ U := by
      filter_upwards [hI,(hf t.val t.property).continuousAt.preimage_mem_nhds hU] with u hu hmem
      exact ⟨hf u hu,hmem⟩
    have hG : ∀ᶠ u in 𝓝 t.val, HasDerivAt g (v (g u)) u ∧ g u ∈ U := by
      have hU' : U ∈ 𝓝 (g t.val) := h₀ ▸ hU
      filter_upwards [hI,(hg t.val t.property).continuousAt.preimage_mem_nhds hU'] with u hu hmem
      exact ⟨hg u hu,hmem⟩
    have hh : f =ᶠ[𝓝 t.val] g :=
      ODE_solution_unique_of_eventually (v := fun _ => v) (s := fun _ => U)
        (Eventually.of_forall fun _ => hL) hF hG h₀
    exact continuous_subtype_val.continuousAt.preimage_mem_nhds hh
  let _ : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp (convex_Ioo a b).isPreconnected
  have hAll : K = univ := (show IsClopen K from ⟨hClosed,hOpen⟩).eq_univ
    ⟨⟨t₀,ht₀⟩,hEq⟩
  intro t ht
  have he : (⟨t,ht⟩ : I) ∈ K := hAll ▸ mem_univ _
  exact he

#print axioms autonomousSolutions_eqOn_of_local_smoothness

end
end Mumford.Cubic
