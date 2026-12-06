import OAI.Analysis.DifferentialForms.Manifold.Holomorphic
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Holomorphic local diffeomorphisms give local diffeomorphisms on the underlying real manifolds. -/

namespace MumfordUpstream

open Set
open scoped Manifold ContDiff Topology

variable {E F M N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]

theorem isLocalDiffeomorphAt_real_of_holomorphic {f : M → N} {x : M}
    (h : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,F) ω f x) :
    IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f x := by
  obtain ⟨c,hx,hf⟩ := h
  let c' : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M N ∞ :=
    { toPartialEquiv := c.toPartialEquiv
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := fun y hy =>
        ((OAI.Analysis.DifferentialForms.Manifold.Holomorphic.contMDiffAt_real_of_complex
          (c.contMDiffOn_toFun.contMDiffAt (c.open_source.mem_nhds hy))).of_le le_top).contMDiffWithinAt
      contMDiffOn_invFun := fun y hy =>
        ((OAI.Analysis.DifferentialForms.Manifold.Holomorphic.contMDiffAt_real_of_complex
          (c.contMDiffOn_invFun.contMDiffAt (c.open_target.mem_nhds hy))).of_le le_top).contMDiffWithinAt }
  exact ⟨c',hx,hf⟩

#print axioms isLocalDiffeomorphAt_real_of_holomorphic

end MumfordUpstream
