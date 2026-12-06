import Mathlib.Algebra.Homology.HomologicalComplex

/-! A normalized component of a cochain composite inherits the two
normalized degree identities of its factors. -/

namespace MumfordUpstream

open CategoryTheory CategoryTheory.Limits HomologicalComplex

theorem cochainComponent_comp_normalized {C : Type*} [Category C] [HasZeroMorphisms C]
    {A B : C} {I J K L M : CochainComplex C ℤ} (n : ℤ)
    (e : I.X n ≅ A) (e' : J.X n ≅ B)
    (i : I ⟶ K) (i' : J ⟶ L) (s : K ⟶ L) (q : L ⟶ M)
    (d : A ⟶ B) (u : B ⟶ M.X n)
    (hs : (i ≫ s).f n = e.hom ≫ d ≫ e'.inv ≫ i'.f n)
    (hq : (i' ≫ q).f n = e'.hom ≫ u) :
    e.inv ≫ (i ≫ s ≫ q).f n = d ≫ u := by
  rw [← Category.assoc i s q, HomologicalComplex.comp_f, hs]
  have hq' : i'.f n ≫ q.f n = e'.hom ≫ u := hq
  simp only [Category.assoc,Iso.inv_hom_id_assoc,hq']

theorem cochainComponent_normalized_of_equal {C : Type*} [Category C] [HasZeroMorphisms C]
    {A : C} {I K L : CochainComplex C ℤ} (n : ℤ) (e : I.X n ≅ A) (i : I ⟶ K)
    {v v' : K ⟶ L} (h : v = v') (u : A ⟶ L.X n)
    (hu : (i ≫ v').f n = e.hom ≫ u) : e.inv ≫ (i ≫ v).f n = u := by
  subst v'
  rw [hu, Iso.inv_hom_id_assoc]

theorem functorMapSquare_postcomp {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {A B B' E : C} {N : D} (v : A ⟶ B) (w : B ⟶ E) (v' : A ⟶ B') (w' : B' ⟶ E)
    (q : F.obj E ⟶ N) (u : F.obj B' ⟶ N)
    (h : v ≫ w = v' ≫ w') (hu : u = F.map w' ≫ q) :
    F.map v ≫ F.map w ≫ q = F.map v' ≫ u := by
  rw [← Category.assoc, ← F.map_comp, h, F.map_comp, Category.assoc, ← hu]

end MumfordUpstream
