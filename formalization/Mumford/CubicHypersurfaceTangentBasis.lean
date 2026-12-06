import Mumford.CubicNativePrincipalConormal
import Mumford.CubicPolynomialNormalCoordinate

/-! Cutting by a principal equation whose differential is a basis vector
gives the tangent basis by deleting that vector. -/

namespace Mumford.Cubic

open KaehlerDifferential Module
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {K A ι : Type*} [CommRing K] [CommRing A] [Algebra K A] [Fintype ι]

private def extendTangentCoordinates {R : Type*} [CommRing R] (i : ι) :
    (TangentVariables i → R) →ₗ[R] (ι → R) := by
  classical
  refine { toFun := fun x j => if h : j ≠ i then x ⟨j,h⟩ else 0, map_add' := ?_, map_smul' := ?_ }
  · intro x y
    funext j
    by_cases h : j = i <;> simp [h]
  · intro r x
    funext j
    by_cases h : j = i <;> simp [h]

/-- The actual quotient Kähler module has a finite frame obtained from
any ambient frame containing the normal differential. -/
def hypersurfaceTangentBasis (b : Basis ι A Ω[A⁄K]) (i : ι) (g : A)
    (hg : D K A g = b i) : Basis (TangentVariables i) (hypersurfaceRing g) Ω[hypersurfaceRing g⁄K] := by
  classical
  let B := hypersurfaceRing g
  let E := B ⊗[A] Ω[A⁄K]
  let L := KaehlerDifferential.mapBaseChange K A B
  let d : Basis ι B E := b.baseChange B
  let f : (TangentVariables i → B) →ₗ[B] Ω[B⁄K] :=
    L.comp (d.equivFun.symm.toLinearMap.comp (extendTangentCoordinates i))
  have hd : d i = 1 ⊗ₜ[A] D K A g := by rw [hg]; exact Basis.baseChange_apply B b i
  have hK : LinearMap.ker L = Submodule.span B {d i} := by
    rw [hd]
    exact hypersurface_mapBaseChange_ker (K := K) g
  have hDi : L (d i) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [hK]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hinj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx₀ : d.equivFun.symm (extendTangentCoordinates i x) ∈ LinearMap.ker L := hx
    rw [hK, Submodule.mem_span_singleton] at hx₀
    obtain ⟨r,hr⟩ := hx₀
    funext j
    have hj := congrArg (fun w : E => d.equivFun w j.val) hr
    change d.equivFun (r • d i) j.val = d.equivFun (d.equivFun.symm (extendTangentCoordinates i x)) j.val at hj
    rw [map_smul, LinearEquiv.apply_symm_apply] at hj
    simpa [Basis.equivFun_apply, extendTangentCoordinates, j.property, Ne.symm j.property] using hj.symm
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨w,hw⟩ := hypersurface_mapBaseChange_surjective (K := K) g z
    let v : TangentVariables i → B := fun j => d.equivFun w j.val
    have hv : extendTangentCoordinates i v = d.equivFun (w - d.equivFun w i • d i) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [extendTangentCoordinates, Basis.equivFun_apply]
      · simp [extendTangentCoordinates, Basis.equivFun_apply, v, hj]
    refine ⟨v, ?_⟩
    change L (d.equivFun.symm (extendTangentCoordinates i v)) = z
    rw [hv, LinearEquiv.symm_apply_apply, map_sub, map_smul, hDi, smul_zero, sub_zero]
    exact hw
  exact Basis.ofEquivFun (LinearEquiv.ofBijective f ⟨hinj,hsurj⟩).symm

#print axioms hypersurfaceTangentBasis

end
end Mumford.Cubic
