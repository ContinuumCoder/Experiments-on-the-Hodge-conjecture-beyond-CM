import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! The adjacent Lefschetz groups give the projection onto the image of
the raising operator along the kernel of the next raising operator. -/

namespace Mumford.LefschetzProjection

noncomputable section

variable {V W U : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W] [AddCommGroup U] [Module ℚ U]

variable (L : U →ₗ[ℚ] V) (M : V →ₗ[ℚ] W) (h : Function.Bijective (M.comp L))

def projection : V →ₗ[ℚ] V :=
  L.comp (((LinearEquiv.ofBijective (M.comp L) h).symm).toLinearMap.comp M)

theorem projection_apply_image (u : U) : projection L M h (L u) = L u := by
  unfold projection
  change L ((LinearEquiv.ofBijective (M.comp L) h).symm ((M.comp L) u)) = L u
  rw [show (M.comp L) u = (LinearEquiv.ofBijective (M.comp L) h) u from rfl,
    LinearEquiv.symm_apply_apply]

theorem raise_projection (v : V) : M (projection L M h v) = M v := by
  unfold projection
  change (LinearEquiv.ofBijective (M.comp L) h) ((LinearEquiv.ofBijective (M.comp L) h).symm (M v)) = M v
  exact (LinearEquiv.ofBijective (M.comp L) h).apply_symm_apply _

theorem projection_mem_image (v : V) : projection L M h v ∈ L.range :=
  LinearMap.mem_range_self L _

theorem subtract_projection_mem_kernel (v : V) : v - projection L M h v ∈ M.ker := by
  rw [LinearMap.mem_ker,map_sub,raise_projection,sub_self]

include h in
theorem range_isCompl_kernel : IsCompl L.range M.ker := by
  refine ⟨?_,?_⟩
  · refine Submodule.disjoint_def.mpr ?_
    rintro _ ⟨u,rfl⟩ hu
    have hu' : (M.comp L) u = (M.comp L) 0 := by
      rw [map_zero]
      exact LinearMap.mem_ker.mp hu
    rw [h.1 hu',map_zero]
  · apply codisjoint_iff.mpr
    apply Submodule.eq_top_iff'.2
    intro v
    exact Submodule.mem_sup.mpr ⟨projection L M h v, projection_mem_image L M h v,
      v - projection L M h v,subtract_projection_mem_kernel L M h v,
      (add_comm _ _).trans (sub_add_cancel _ _)⟩

theorem projection_preserves_pairing (P : LinearMap.BilinForm ℚ V) (B : U →ₗ[ℚ] W →ₗ[ℚ] ℚ)
    (hP : P.IsSymm) (hB : ∀ u v, P (L u) v = B u (M v)) (x y : V) :
    P (projection L M h x) y = P x (projection L M h y) := by
  have orthogonal (a b : V) : P (projection L M h a) (b - projection L M h b) = 0 := by
    obtain ⟨u,hu⟩ := projection_mem_image L M h a
    rw [← hu,hB,LinearMap.mem_ker.mp (subtract_projection_mem_kernel L M h b),map_zero]
  have left := orthogonal x y
  have right := orthogonal y x
  rw [map_sub,sub_eq_zero] at left right
  calc
    P (projection L M h x) y = P (projection L M h x) (projection L M h y) := left
    _ = P (projection L M h y) (projection L M h x) := hP.eq _ _
    _ = P (projection L M h y) x := right.symm
    _ = P x (projection L M h y) := hP.eq _ _

#print axioms range_isCompl_kernel
#print axioms projection_preserves_pairing

end
end Mumford.LefschetzProjection
