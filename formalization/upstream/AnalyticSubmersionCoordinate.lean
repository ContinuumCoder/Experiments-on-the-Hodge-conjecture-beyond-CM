import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A holomorphic map with surjective derivative may be retained as
the first coordinates of a local inverse-function chart. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open Function
open scoped ContDiff

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

private theorem surjectiveContinuousLinearEquivProd (D : E →L[ℂ] F) (hD : Surjective D) :
    ∃ L : E ≃L[ℂ] (F × D.ker), ∀ z, (L z).1 = D z := by
  let d := D.toLinearMap
  obtain ⟨r,hr⟩ := d.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hD)
  have hR (z : F) : D (r z) = z := DFunLike.congr_fun hr z
  let s : E →ₗ[ℂ] D.ker := (LinearMap.id - r.comp d).codRestrict D.ker fun z => by
    change D (z - r (D z)) = 0
    rw [map_sub,hR,sub_self]
  let L : E ≃ₗ[ℂ] (F × D.ker) :=
    { __ := d.prod s
      invFun := fun z => r z.1 + z.2.val
      left_inv := by
        intro t
        change r (D t) + (t - r (D t)) = t
        abel
      right_inv := by
        rintro ⟨u,w⟩
        have hw : D w = 0 := w.property
        apply Prod.ext
        · change D (r u + w) = u
          rw [map_add,hR,hw,add_zero]
        · apply Subtype.ext
          change r u + w.val - r (D (r u + w.val)) = w.val
          rw [map_add,hR,hw,add_zero]
          abel }
  exact ⟨L.toContinuousLinearEquiv,fun _ => rfl⟩

theorem exists_analyticSubmersionCoordinate (f : E → F) (x : E)
    (hA : AnalyticAt ℂ f x) (hD : Surjective (fderiv ℂ f x)) :
    ∃ e : OpenPartialHomeomorph E (F × (fderiv ℂ f x).ker), x ∈ e.source ∧
      (∀ z, (e z).1 = f z) ∧ AnalyticAt ℂ e x ∧ AnalyticAt ℂ e.symm (e x) := by
  let D := fderiv ℂ f x
  let _ : CompleteSpace E := FiniteDimensional.complete ℂ E
  let _ : CompleteSpace F := FiniteDimensional.complete ℂ F
  let _ : CompleteSpace D.ker := FiniteDimensional.complete ℂ D.ker
  obtain ⟨L,hL⟩ := surjectiveContinuousLinearEquivProd D hD
  let l := (ContinuousLinearMap.snd ℂ F D.ker).comp L.toContinuousLinearMap
  let g (z : E) := (f z,l z)
  have hG : AnalyticAt ℂ g x := hA.prod (l.analyticAt x)
  have hProd : D.prod l = L.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro z
    apply Prod.ext
    · exact (hL z).symm
    · rfl
  have hDG : HasFDerivAt g L.toContinuousLinearMap x := by
    rw [← hProd]
    exact hA.differentiableAt.hasFDerivAt.prodMk l.hasFDerivAt
  let hω : ContDiffAt ℂ ω g x := hG.contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by decide
  let e := hω.toOpenPartialHomeomorph g hDG hn
  refine ⟨e,hω.mem_toOpenPartialHomeomorph_source hDG hn,fun _ => rfl,hG,?_⟩
  exact (hω.to_localInverse hDG hn).analyticAt

#print axioms exists_analyticSubmersionCoordinate

end
end MumfordUpstream.RelativeBoundaryCoordinates
