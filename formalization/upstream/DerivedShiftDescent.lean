import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
import Mathlib.Algebra.Group.Int.Defs

/-! # A normalized natural transformation commutes with shifts after derivation -/

namespace MumfordUpstream.DerivedShiftDescent

open CategoryTheory

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000

variable {C D V : Type*} [Category C] [Category D] [Category V]
  [HasShift C ℤ] [HasShift D ℤ] [HasShift V ℤ]
  (L : C ⥤ D) (A : C ⥤ V) (F G : D ⥤ V)
  [L.CommShift ℤ] [A.CommShift ℤ] [F.CommShift ℤ] [G.CommShift ℤ]
  (u : A ⟶ L ⋙ F) (a : F ⟶ G)
  [NatTrans.CommShift u ℤ] [NatTrans.CommShift (u ≫ Functor.whiskerLeft L a) ℤ]

private theorem shift_app_comm_of_epi_on_model (r : ℤ) (K : C) [Epi (u.app (K⟦r⟧))] :
    (F.commShiftIso r).hom.app (L.obj K) ≫ (a.app (L.obj K))⟦r⟧' =
      a.app ((L.obj K)⟦r⟧) ≫ (G.commShiftIso r).hom.app (L.obj K) := by
  let T := shiftFunctor V r
  let l := (L.commShiftIso r).app K
  let f := (F.commShiftIso r).hom.app (L.obj K)
  let g := (G.commShiftIso r).hom.app (L.obj K)
  let p := (A.commShiftIso r).hom.app K
  let v := u.app (K⟦r⟧)
  let q := a.app (L.obj K)
  let s := a.app (L.obj (K⟦r⟧))
  let t := a.app ((L.obj K)⟦r⟧)
  have hu : p ≫ T.map (u.app K) = v ≫ F.map l.hom ≫ f := by
    simpa only [T, p, v, l, f, Iso.app_hom, Functor.commShiftIso_comp_hom_app, Category.assoc] using
      (NatTrans.shift_app_comm u r K)
  have ha : p ≫ T.map (u.app K) ≫ T.map q = v ≫ s ≫ G.map l.hom ≫ g := by
    simpa only [T, p, q, v, s, l, g, Iso.app_hom, Functor.commShiftIso_comp_hom_app, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.map_comp, Category.assoc] using
      (NatTrans.shift_app_comm (u ≫ Functor.whiskerLeft L a) r K)
  have hn : F.map l.hom ≫ t = s ≫ G.map l.hom := a.naturality l.hom
  let r₀ := F.mapIso l
  let : Epi (v ≫ r₀.hom) := inferInstance
  apply (cancel_epi (v ≫ r₀.hom)).mp
  change (v ≫ F.map l.hom) ≫ (f ≫ T.map q) = (v ≫ F.map l.hom) ≫ (t ≫ g)
  calc
    _ = (v ≫ F.map l.hom ≫ f) ≫ T.map q := by simp only [Category.assoc]
    _ = _ := by
      rw [← hu]
      simp only [Category.assoc, ha]
      simpa only [Category.assoc] using congrArg (fun z => v ≫ z ≫ g) hn.symm

/-- Shift compatibility descends after checking normalization on a cover of
the derived objects by models on which the shifted unit is an epimorphism. -/
theorem commShift_of_normalizedUnit
    (models : ∀ (r : ℤ) (X : D), ∃ K : C, Nonempty (L.obj K ≅ X) ∧ Epi (u.app (K⟦r⟧))) :
    NatTrans.CommShift a ℤ := by
  constructor
  intro r
  let p := (F.commShiftIso r).hom ≫ Functor.whiskerRight a (shiftFunctor V r)
  let q := Functor.whiskerLeft (shiftFunctor D r) a ≫ (G.commShiftIso r).hom
  change p = q
  ext X
  obtain ⟨K, ⟨e⟩, he⟩ := models r X
  let : Epi (u.app (K⟦r⟧)) := he
  have hK : p.app (L.obj K) = q.app (L.obj K) := shift_app_comm_of_epi_on_model L A F G u a r K
  let b := (shiftFunctor D r ⋙ F).mapIso e
  exact (cancel_epi b.hom).mp ((p.naturality e.hom).trans
    ((congrArg (· ≫ (G ⋙ shiftFunctor V r).map e.hom) hK).trans (q.naturality e.hom).symm))

#print axioms commShift_of_normalizedUnit

section EssentiallySurjectiveSource

variable {B : Type*} [Category B] [HasShift B ℤ]
  (P : B ⥤ D) [P.CommShift ℤ] [P.EssSurj]
  {F₀ F₁ : D ⥤ V} [F₀.CommShift ℤ] [F₁.CommShift ℤ]
  (t : F₀ ⟶ F₁) [NatTrans.CommShift (Functor.whiskerLeft P t) ℤ]
include P

/-- Shift compatibility can be checked on an essentially surjective
family of models. -/
theorem commShift_of_essSurj_whiskering : NatTrans.CommShift t ℤ := by
  let u := 𝟙 (P ⋙ F₀)
  have he : u ≫ Functor.whiskerLeft P t = Functor.whiskerLeft P t := Category.id_comp _
  let : NatTrans.CommShift (u ≫ Functor.whiskerLeft P t) ℤ := he.symm ▸ inferInstance
  exact commShift_of_normalizedUnit P (P ⋙ F₀) F₀ F₁ u t fun _ X =>
    ⟨P.objPreimage X, ⟨P.objObjPreimageIso X⟩, inferInstanceAs (Epi (𝟙 _))⟩

#print axioms commShift_of_essSurj_whiskering

end EssentiallySurjectiveSource

section FaithfulTarget

variable {B : Type*} [Category B] [HasShift B ℤ]
  {F₁ F₂ : C ⥤ D} (a₀ : F₁ ⟶ F₂) (T : D ⥤ B)
  [F₁.CommShift ℤ] [F₂.CommShift ℤ] [T.CommShift ℤ] [T.Faithful]
  [NatTrans.CommShift (Functor.whiskerRight a₀ T) ℤ]
include T

/-- A faithful shift-compatible functor detects shift compatibility. -/
theorem commShift_of_faithful_whiskering : NatTrans.CommShift a₀ ℤ := by
  constructor
  intro r
  ext K
  let X := shiftFunctor D r
  let Y := shiftFunctor B r
  let e := (T.commShiftIso r).hom
  let f := (F₁.commShiftIso r).hom.app K
  let g := (F₂.commShiftIso r).hom.app K
  let x := a₀.app K
  let y := a₀.app (K⟦r⟧)
  have h : (T.map f ≫ e.app (F₁.obj K)) ≫ Y.map (T.map x) =
      T.map y ≫ T.map g ≫ e.app (F₂.obj K) := by
    simpa only [X, Y, e, f, g, x, y, Functor.commShiftIso_comp_hom_app, Functor.whiskerRight_app] using
      NatTrans.shift_app_comm (Functor.whiskerRight a₀ T) r K
  have hn : e.app (F₁.obj K) ≫ Y.map (T.map x) = T.map (X.map x) ≫ e.app (F₂.obj K) :=
    (e.naturality x).symm
  change f ≫ X.map x = y ≫ g
  apply T.map_injective
  apply (cancel_mono (e.app (F₂.obj K))).mp
  rw [T.map_comp, T.map_comp]
  simpa only [Category.assoc, hn] using h

#print axioms commShift_of_faithful_whiskering

end FaithfulTarget

end

end MumfordUpstream.DerivedShiftDescent
