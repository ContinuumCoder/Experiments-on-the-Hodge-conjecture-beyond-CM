import Mumford.CurveDerivedPushforward

/-! # Functoriality of the single-degree derived comparison -/

namespace Mumford.SingleDegreeNormalization

open CategoryTheory Functor Limits
open Mumford.CurveDerivedPushforward

noncomputable section

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

/-- Taking the cohomology of a single-degree complex is naturally the
identity on its coefficient object. -/
def singleCohomologyIso (A : Type*) [Category A] [Abelian A] [HasDerivedCategory A] (n : ℤ) :
    DerivedCategory.Plus.singleFunctor A n ⋙ DerivedCategory.Plus.homologyFunctor A n ≅ 𝟭 A := by
  let D := DerivedCategory.homologyFunctor A n
  let S := DerivedCategory.Plus.singleFunctor A n
  let b := DerivedCategory.Plus.singleFunctorιIso A n
  let e := DerivedCategory.singleFunctorCompHomologyFunctorIso A n
  refine NatIso.ofComponents (fun W => D.mapIso (b.app W) ≪≫ e.app W) ?_
  intro X Y f
  have hb := congrArg D.map (b.hom.naturality f)
  have he : D.map ((DerivedCategory.singleFunctor A n).map f) ≫ e.hom.app Y = e.hom.app X ≫ f :=
    e.hom.naturality f
  simp only [Functor.map_comp] at hb
  change D.map ((S ⋙ DerivedCategory.Plus.ι).map f) ≫ D.map (b.hom.app Y) ≫ e.hom.app Y =
    (D.map (b.hom.app X) ≫ e.hom.app X) ≫ f
  rw [← Category.assoc, hb, Category.assoc, he, ← Category.assoc]

/-- The single-degree comparison induces the identity in its sole
cohomological degree under the native cohomology identification. -/
theorem singleDegreeIso_homology_normalized (K : DerivedCategory.Plus A) (n : ℤ) [K.IsGE n] [K.IsLE n] :
    (DerivedCategory.Plus.homologyFunctor A n).map (singleDegreeIso K n).hom ≫
      (singleCohomologyIso A n).hom.app ((DerivedCategory.Plus.homologyFunctor A n).obj K) = 𝟙 _ := by
  classical
  unfold singleDegreeIso
  generalize (Classical.indefiniteDescription _
    (DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE (DerivedCategory.Plus.ι.obj K) n)) = w
  obtain ⟨W, hw⟩ := w
  · let H := DerivedCategory.Plus.homologyFunctor A n
    let S := DerivedCategory.Plus.singleFunctor A n
    let eX := Classical.choice hw
    let e := DerivedCategory.Plus.ι.preimageIso (eX ≪≫ (DerivedCategory.Plus.singleFunctorιIso A n).symm.app W)
    let b := H.mapIso e ≪≫
      (DerivedCategory.homologyFunctor A n).mapIso ((DerivedCategory.Plus.singleFunctorιIso A n).app W) ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso A n).app W
    have hn := (singleCohomologyIso A n).hom.naturality b.inv
    change H.map (e.hom ≫ S.map b.inv) ≫ (singleCohomologyIso A n).hom.app (H.obj K) = 𝟙 _
    rw [H.map_comp, Category.assoc]
    change H.map e.hom ≫ (S ⋙ H).map b.inv ≫ (singleCohomologyIso A n).hom.app (H.obj K) = 𝟙 _
    rw [hn]
    change (H.map e.hom ≫ (singleCohomologyIso A n).hom.app W ≫ b.inv) = 𝟙 _
    rw [← Category.assoc]
    exact b.hom_inv_id

/-- The normalized single-degree comparison is natural in maps between
complexes concentrated in that degree. -/
theorem singleDegreeIso_natural {K L : DerivedCategory.Plus A} (n : ℤ)
    [K.IsGE n] [K.IsLE n] [L.IsGE n] [L.IsLE n] (u : K ⟶ L) :
    u ≫ (singleDegreeIso L n).hom = (singleDegreeIso K n).hom ≫
      (DerivedCategory.Plus.singleFunctor A n).map ((DerivedCategory.Plus.homologyFunctor A n).map u) := by
  let H := DerivedCategory.Plus.homologyFunctor A n
  let S := DerivedCategory.Plus.singleFunctor A n
  let e := singleCohomologyIso A n
  let k := singleDegreeIso K n
  let l := singleDegreeIso L n
  let : S.Full := Functor.Full.of_comp_faithful_iso (DerivedCategory.Plus.singleFunctorιIso A n)
  let v := k.inv ≫ u ≫ l.hom
  let w := S.preimage v
  have hv : S.map w = v := Functor.map_preimage _ _
  have hu : u ≫ l.hom = k.hom ≫ S.map w := by
    rw [hv]
    exact (k.hom_inv_id_assoc (u ≫ l.hom)).symm
  have hk : H.map k.hom ≫ e.hom.app (H.obj K) = 𝟙 _ := singleDegreeIso_homology_normalized K n
  have hl : H.map l.hom ≫ e.hom.app (H.obj L) = 𝟙 _ := singleDegreeIso_homology_normalized L n
  have hn : H.map (S.map w) ≫ e.hom.app (H.obj L) = e.hom.app (H.obj K) ≫ w := e.hom.naturality w
  have h₁ : H.map (u ≫ l.hom) ≫ e.hom.app (H.obj L) = H.map u := by
    rw [H.map_comp, Category.assoc, hl, Category.comp_id]
  have h₂ : H.map (k.hom ≫ S.map w) ≫ e.hom.app (H.obj L) = w := by
    rw [H.map_comp, Category.assoc, hn, ← Category.assoc, hk, Category.id_comp]
  have hw : w = H.map u := h₂.symm.trans ((congrArg (fun a => H.map a ≫ e.hom.app (H.obj L)) hu).symm.trans h₁)
  exact hu.trans (congrArg (fun z => k.hom ≫ S.map z) hw)

#print axioms singleDegreeIso_homology_normalized
#print axioms singleDegreeIso_natural

end

end Mumford.SingleDegreeNormalization
