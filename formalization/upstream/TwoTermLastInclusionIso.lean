import Mumford.TwoTermHypercohomology

/-! The last-term inclusion realizes the coefficient itself in the last
degree of the two-term complex. -/

namespace Mumford.TwoTermHypercohomology

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category C] [Abelian C]

theorem lastTermInclusion_f_isIso {A B : C} (f : A ⟶ B) (n : ℤ) :
    IsIso ((lastTermInclusion f n).hom.f n) := by
  let g := (CochainComplex.singleFunctor C n).map f
  change IsIso (homotopyCofiber.inrX g n)
  refine ⟨⟨homotopyCofiber.sndX g n, homotopyCofiber.inrX_sndX g n, ?_⟩⟩
  have h : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
  apply homotopyCofiber.ext_to_X g n (n + 1) h
  · exact (isZero_single_obj_X (.up ℤ) n A (n + 1) (by omega)).eq_of_tgt _ _
  · rw [Category.assoc, homotopyCofiber.inrX_sndX, Category.comp_id, Category.id_comp]

#print axioms lastTermInclusion_f_isIso

end
end Mumford.TwoTermHypercohomology
