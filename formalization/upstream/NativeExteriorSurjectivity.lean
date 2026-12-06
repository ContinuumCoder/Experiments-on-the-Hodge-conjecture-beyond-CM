import MumfordUpstream.NativeCubicExteriorComparison

/-! # A marking that hits the eight words is rationally surjective -/

namespace Mumford.QuaternionHodgeStructure

open Module
open scoped TensorProduct

noncomputable section

variable {U V ι : Type*} [AddCommGroup U] [AddCommGroup V] [Module ℚ U] [Module ℚ V]

private def descend (p : ℂ →ₗ[ℚ] ℚ) (W : Type*) [AddCommGroup W] [Module ℚ W] : ℂ ⊗[ℚ] W →ₗ[ℚ] W :=
  (TensorProduct.lid ℚ W).toLinearMap.comp (TensorProduct.map p LinearMap.id)

/-- A nonzero multiple of every member of a complex basis suffices to
prove surjectivity of the underlying rational Betti map. -/
theorem surjective_of_nonzero_marked_basis (f : U →ₗ[ℚ] V)
    (d : Basis ι ℂ (ℂ ⊗[ℚ] V)) (s : ℂ) (hs : s ≠ 0)
    (h : ∀ j, ∃ u : ℂ ⊗[ℚ] U, f.baseChange ℂ u = s • d j) : Function.Surjective f := by
  have hLe : Submodule.span ℂ (Set.range d) ≤ (f.baseChange ℂ).range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨u,hu⟩ := h j
    exact ⟨s⁻¹ • u, by rw [map_smul, hu, inv_smul_smul₀ hs]⟩
  have hc : Function.Surjective (f.baseChange ℂ) := by
    rw [d.span_eq] at hLe
    exact LinearMap.range_eq_top.mp (top_unique hLe)
  obtain ⟨p,hp⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective ℚ ℂ))
  have hp₁ : p 1 = 1 := by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply, Algebra.linearMap_apply, map_one] using
      LinearMap.congr_fun hp (1 : ℚ)
  have hDescend (u : ℂ ⊗[ℚ] U) : f (descend p U u) = descend p V (f.baseChange ℂ u) := by
    induction u using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a x => simp [descend, LinearMap.baseChange_tmul, TensorProduct.map_tmul,
        TensorProduct.lid_tmul, map_smul]
  intro x
  obtain ⟨u,hu⟩ := hc ((1 : ℂ) ⊗ₜ[ℚ] x)
  refine ⟨descend p U u, ?_⟩
  rw [hDescend, hu]
  simp [descend, TensorProduct.map_tmul, TensorProduct.lid_tmul, hp₁]

#print axioms surjective_of_nonzero_marked_basis

end

end Mumford.QuaternionHodgeStructure
