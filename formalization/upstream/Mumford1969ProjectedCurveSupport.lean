import MumfordUpstream.Mumford1969LeraySupportAssembly

/-! A geometric trace can carry a boundary contribution in the kernel
of the final cohomological projection. Curve generation is applied to
the actual coniveau contribution before projecting. -/

namespace Mumford.Mumford1969LeraySupportAssembly

open Mumford.Betti
open Mumford.Coniveau (geometricConiveau)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

theorem exists_projected_curve_range_of_trace_support {G P : Variety}
    (trace : G.rationalCohomology 5 →ₗ[ℚ] P.rationalCohomology 5)
    (odd : Submodule ℚ (G.rationalCohomology 5))
    (proj : Module.End ℚ (P.rationalCohomology 5))
    (hSupport : odd.map trace ≤ geometricConiveau P 2 5 ⊔ proj.ker)
    (hVial : DegreeFiveCurveGeneration P)
    {J : Type} (word : J → ℂ ⊗[ℚ] P.rationalCohomology 5)
    (hWord : ∀ i, word i ∈ ((proj.comp (trace.comp odd.subtype)).baseChange ℂ).range) :
    ∃ (r : ℕ) (C : Fin r → Variety) (Z : ∀ i, CurveCorrespondence (C i) P),
      ∀ i, word i ∈ ((proj.comp (sumForward Z)).baseChange ℂ).range := by
  obtain ⟨r,C,Z,hZ⟩ := hVial
  have h : (proj.comp (trace.comp odd.subtype)).range ≤ (proj.comp (sumForward Z)).range := by
    rintro _ ⟨x,rfl⟩
    have hx := hSupport (show trace (x : G.rationalCohomology 5) ∈ odd.map trace from
      ⟨x.val,x.property,rfl⟩)
    obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y,hy⟩ := hZ ha
    refine ⟨y,?_⟩
    change proj (sumForward Z y) = proj (trace x.val)
    rw [hy, ← hab, map_add, LinearMap.mem_ker.mp hb, add_zero]
  exact ⟨r,C,Z,fun i => baseChange_range_mono _ _ h (hWord i)⟩

#print axioms exists_projected_curve_range_of_trace_support

end
end Mumford.Mumford1969LeraySupportAssembly
