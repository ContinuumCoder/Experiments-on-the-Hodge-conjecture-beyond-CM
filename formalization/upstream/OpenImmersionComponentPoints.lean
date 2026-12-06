import OAI.AlgebraicGeometry.Divisors.LineBundles.FiberFundamentalCycle

/-! Generic points of irreducible components in an algebraic open
are the generic points of the ambient components that lie in the open. -/

namespace MumfordUpstream.OpenImmersionComponentPoints

open AlgebraicGeometry CategoryTheory Order Set TopologicalSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.FiberFundamentalCycle.BundleCycles

noncomputable section

theorem componentGenericPoint_injective (X : Scheme.{0}) :
    Function.Injective (componentGenericPoint X) := by
  intro C D h
  apply Subtype.ext
  have hC := C.property.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ C.property)
  have hD := D.property.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ D.property)
  exact hC.symm.trans ((congrArg (fun z : X => closure {z}) h).trans hD)

theorem mem_componentGenericPoint_range_iff (X : Scheme.{0}) (x : X) :
    x ∈ range (componentGenericPoint X) ↔ coheight x = 0 := by
  constructor
  · rintro ⟨C,rfl⟩
    exact componentGenericPoint_coheight X C
  · intro hx
    let Z := irreducibleSetEquivPoints.symm x
    have hMax : IsMax Z :=
      irreducibleSetEquivPoints.isMax_apply.mp (by simpa [Z] using (coheight_eq_zero.mp hx))
    refine ⟨⟨(Z : Set X), Z.isIrreducible, ?_⟩, irreducibleSetEquivPoints.apply_symm_apply x⟩
    intro W hW hZW
    have hW' : Z ≤ ⟨closure W,hW.closure,isClosed_closure⟩ := hZW.trans subset_closure
    have h := hMax hW'
    exact subset_closure.trans h

theorem coheight_zero_iff_of_openImmersion {X Y : Scheme.{0}} (j : X ⟶ Y)
    [IsOpenImmersion j] (x : X) : coheight (j x) = 0 ↔ coheight x = 0 := by
  let _ : PartialOrder X := specializationOrder X
  let _ : PartialOrder Y := specializationOrder Y
  rw [coheight_eq_zero, coheight_eq_zero]
  constructor
  · intro h y hy
    have hy' := h (Scheme.le_iff_specializes.mpr ((Scheme.le_iff_specializes.mp hy).map j.continuous))
    exact Scheme.le_iff_specializes.mpr
      (j.isOpenEmbedding.isInducing.specializes_iff.mp (Scheme.le_iff_specializes.mp hy'))
  · intro h y hy
    have hyRange : y ∈ range j :=
      (Scheme.le_iff_specializes.mp hy).mem_open j.isOpenEmbedding.isOpen_range (mem_range_self x)
    obtain ⟨z, rfl⟩ := hyRange
    have hz : x ≤ z := Scheme.le_iff_specializes.mpr
      (j.isOpenEmbedding.isInducing.specializes_iff.mp (Scheme.le_iff_specializes.mp hy))
    exact Scheme.le_iff_specializes.mpr ((Scheme.le_iff_specializes.mp (h hz)).map j.continuous)

#print axioms mem_componentGenericPoint_range_iff
#print axioms coheight_zero_iff_of_openImmersion

end

end MumfordUpstream.OpenImmersionComponentPoints
