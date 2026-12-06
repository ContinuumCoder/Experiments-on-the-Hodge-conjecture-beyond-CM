import OAI.AlgebraicGeometry.Crystalline.Cohomology.HodgeFiltrationD

/-! A morphism of complexes after an additive functor restricts
to the literal degree cutoff on each complex. -/

namespace MumfordUpstream

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open OAI.AlgebraicGeometry.Crystalline.Cohomology.HodgeFiltrationD

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.Additive]
  (K : CochainComplex C ℕ) (L : CochainComplex D ℕ)
  (f : (F.mapHomologicalComplex (.up ℕ)).obj K ⟶ L) (r : ℤ)

private theorem functor_map_eqToHom {a b : C} (h : a = b) :
    F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
  cases h
  exact F.map_id a

private def additiveBrutalMapTerm (n : ℕ) :
    F.obj (HodgeFiltration.term K r n) ⟶ HodgeFiltration.term L r n :=
  if h : r ≤ (n : ℤ) then
    F.map (eqToHom (by simp [HodgeFiltration.term,h])) ≫ f.f n ≫
      eqToHom (by simp [HodgeFiltration.term,h])
  else 0

/-- Restrict an additive comparison to the two brutal truncations. -/
def additiveBrutalMap :
    (F.mapHomologicalComplex (.up ℕ)).obj (HodgeFiltration.brutal K r) ⟶
      HodgeFiltration.brutal L r where
  f := additiveBrutalMapTerm F K L f r
  comm' n m h := by
    change n+1 = m at h
    subst m
    change additiveBrutalMapTerm F K L f r n ≫ (HodgeFiltration.brutal L r).d n (n+1) =
      F.map ((HodgeFiltration.brutal K r).d n (n+1)) ≫ additiveBrutalMapTerm F K L f r (n+1)
    rw [show (HodgeFiltration.brutal L r).d n (n+1) = HodgeFiltration.d L r n from CochainComplex.of_d _ _ n,
      show (HodgeFiltration.brutal K r).d n (n+1) = HodgeFiltration.d K r n from CochainComplex.of_d _ _ n]
    by_cases hn : r ≤ (n : ℤ)
    · have hm : r ≤ ((n+1 : ℕ) : ℤ) := by omega
      simp only [additiveBrutalMapTerm, HodgeFiltration.d, dite_eq_left hn, dite_eq_left hm,
        Functor.map_comp, functor_map_eqToHom, Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (f.f n), f.comm n (n+1), Category.assoc]
      rfl
    · simp only [additiveBrutalMapTerm, HodgeFiltration.d, dite_eq_right hn, Functor.map_zero, zero_comp]

theorem additiveBrutalMap_f_retained (n : ℕ) (hn : r ≤ (n : ℤ)) :
    (additiveBrutalMap F K L f r).f n =
      F.map (eqToHom (by simp [HodgeFiltration.brutal,HodgeFiltration.term,hn])) ≫ f.f n ≫
        eqToHom (by simp [HodgeFiltration.brutal,HodgeFiltration.term,hn]) :=
  dif_pos hn

#print axioms additiveBrutalMap

end
end MumfordUpstream
