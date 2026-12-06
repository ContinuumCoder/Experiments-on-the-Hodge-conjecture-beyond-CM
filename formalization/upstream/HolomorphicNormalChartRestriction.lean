import MumfordUpstream.HolomorphicFormChartTransport

/-! A normalized holomorphic chart can be restricted to any open of
its target while preserving the literal coordinate functions. -/

namespace MumfordUpstream.HolomorphicFormChartTransport

open TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable {E F X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace E X] [ChartedSpace F Y]
  (Q : OpenPartialHomeomorph X Y) (V : Opens Y)

def restrictChartTarget : OpenPartialHomeomorph X Y := (Q.symm.restrOpen V V.isOpen).symm

theorem restrictChartTarget_source : (restrictChartTarget Q V).source = Q.source ∩ Q ⁻¹' V := rfl

theorem restrictChartTarget_target (h : (V : Set Y) ⊆ Q.target) : (restrictChartTarget Q V).target = V := by
  change Q.target ∩ (V : Set Y) = V
  exact Set.inter_eq_right.mpr h

theorem restrictChartTarget_apply (x : X) : restrictChartTarget Q V x = Q x := rfl

theorem restrictChartTarget_symm_apply (y : Y) : (restrictChartTarget Q V).symm y = Q.symm y := rfl

theorem restrictChartTarget_contMDiffOn {n : ℕ∞ω}
    (h : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,F) n Q Q.source) :
    ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,F) n (restrictChartTarget Q V) (restrictChartTarget Q V).source :=
  h.mono (fun _ hx => hx.1)

theorem restrictChartTarget_symm_contMDiffOn {n : ℕ∞ω}
    (h : ContMDiffOn 𝓘(ℂ,F) 𝓘(ℂ,E) n Q.symm Q.target) :
    ContMDiffOn 𝓘(ℂ,F) 𝓘(ℂ,E) n (restrictChartTarget Q V).symm (restrictChartTarget Q V).target :=
  h.mono (fun _ hy => hy.1)

#print axioms restrictChartTarget_target
#print axioms restrictChartTarget_symm_contMDiffOn

end
end MumfordUpstream.HolomorphicFormChartTransport
