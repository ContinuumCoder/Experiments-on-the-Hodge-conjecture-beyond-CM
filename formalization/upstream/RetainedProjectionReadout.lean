import MumfordUpstream.RestrictedPushforwardHomExt

/-! A filtered realization downstairs is determined on each retained
term by its ordinary coefficient on the same open. -/

namespace MumfordUpstream.DerivedRestrictionAdjunction

open CategoryTheory TopologicalSpace HomologicalComplex

noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem retainedProjection_read
    {C D E : Type*} [Category C] [Category D] [Category E]
    {R : C ⥤ D} {P : D ⥤ C} {A : E ⥤ D} {Q : E ⥤ C}
    (adj : R ⊣ P) (χ : A ⋙ P ≅ Q)
    {I J K M L : C} {T : E} (m : I ⟶ J) [Epi (R.map m)] (p : J ⟶ K)
    [Epi p] (z : K ≅ L) (a : K ⟶ M) (b : M ⟶ Q.obj T)
    (x : L ⟶ Q.obj T) {c : J ⟶ L} {r : C} (v : I ⟶ r) (w : r ⟶ L)
    (h₀ : p ≫ z.hom = c) (h₁ : m ≫ c = v ≫ w) (h₂ : m ≫ p ≫ a ≫ b = v ≫ w ≫ x) :
    z.inv ≫ a ≫ b = x := by
  have h : p ≫ a ≫ b = p ≫ z.hom ≫ x := by
    apply HomToCompositeRestrictedPushforward_ext adj χ m
    calc
      m ≫ p ≫ a ≫ b = v ≫ w ≫ x := h₂
      _ = (v ≫ w) ≫ x := (Category.assoc v w x).symm
      _ = (m ≫ c) ≫ x := congrArg (· ≫ x) h₁.symm
      _ = m ≫ p ≫ z.hom ≫ x := by rw [← h₀]; simp only [Category.assoc]
  have h' : a ≫ b = z.hom ≫ x := (cancel_epi p).mp h
  rw [h',Iso.inv_hom_id_assoc]

#print axioms retainedProjection_read

end
end MumfordUpstream.DerivedRestrictionAdjunction

