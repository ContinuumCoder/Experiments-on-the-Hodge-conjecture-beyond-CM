import MumfordUpstream.DerivedRestrictionAdjunction

/-! A cochain morphism to direct image factors canonically through any
comparison that becomes an isomorphism on the restricted site. -/

namespace MumfordUpstream.DerivedRestrictionAdjunction

open CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  {G : C ⥤ D} {F : D ⥤ C} [G.Additive] [F.Additive]
  (adj : G ⊣ F) {J K : CochainComplex.Plus C} {L : CochainComplex.Plus D}
  (m : J ⟶ K) [IsIso (G.mapCochainComplexPlus.map m)]
  (a : J ⟶ F.mapCochainComplexPlus.obj L)

def factorIntoCochainDirectImage : K ⟶ F.mapCochainComplexPlus.obj L :=
  let e := cochainAdjunction G F adj
  e.homEquiv K L (inv (G.mapCochainComplexPlus.map m) ≫ (e.homEquiv J L).symm a)

theorem factorIntoCochainDirectImage_comp :
    m ≫ factorIntoCochainDirectImage adj m a = a := by
  let e := cochainAdjunction G F adj
  let g := G.mapCochainComplexPlus
  let b := (e.homEquiv J L).symm a
  change m ≫ e.homEquiv K L (inv (g.map m) ≫ b) = a
  rw [← e.homEquiv_naturality_left, IsIso.hom_inv_id_assoc]
  exact (e.homEquiv J L).apply_symm_apply a

#print axioms factorIntoCochainDirectImage_comp

end
end MumfordUpstream.DerivedRestrictionAdjunction
