import MumfordUpstream.ClosedAnalyticResidueRestriction
import MumfordUpstream.PositiveSignedResidueShift

/-! Cohomological shifts preserve the underlying component maps with
the canonical degree identification. -/

namespace MumfordUpstream.PositiveCochainDerivedDirectImage

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MumfordUpstream.HypercohomologyCochainShift

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {C : Type*} [Category C] [Abelian C]

private abbrev I := CochainComplex.Plus.ι C

def plusCochainShiftComponentIso (K : CochainComplex.Plus C) (s n : ℤ) :
    (K⟦s⟧).obj.X n ≅ K.obj.X (n+s) :=
  (HomologicalComplex.eval C (.up ℤ) n).mapIso (((I.commShiftIso s).app K))

theorem plusCochainShift_map_component {K L : CochainComplex.Plus C}
    (m : K ⟶ L) (s n : ℤ) :
    (m⟦s⟧').hom.f n ≫ (plusCochainShiftComponentIso L s n).hom =
      (plusCochainShiftComponentIso K s n).hom ≫ m.hom.f (n+s) := by
  exact congrArg (fun f : (K⟦s⟧).obj ⟶ L.obj⟦s⟧ => f.f n)
    ((I.commShiftIso s).hom.naturality m)

theorem plusCochainShift_pushforward_component {D : Type*} [Category D] [Abelian D]
    (P : C ⥤ D) [P.Additive] (L : CochainComplex.Plus C) (s n : ℤ) :
    (((P.mapCochainComplexPlus).commShiftIso s).inv.app L).hom.f n ≫
      P.map (plusCochainShiftComponentIso L s n).hom =
      (plusCochainShiftComponentIso (P.mapCochainComplexPlus.obj L) s n).hom := by
  let F := P.mapCochainComplexPlus
  let G := CochainComplex.Plus.ι D
  let H := CochainComplex.Plus.ι C ⋙ P.mapHomologicalComplex (.up ℤ)
  let u : F ⋙ G ≅ H := (CochainComplex.plus D).liftCompιIso H _
  let h₀ := Functor.CommShift.OfComp.map_iso_inv_app u s L
  have hU (J : CochainComplex.Plus C) : u.hom.app J = 𝟙 _ := rfl
  have hV (J : CochainComplex.Plus C) : u.inv.app J = 𝟙 _ := rfl
  simp only [hU,hV,Category.id_comp,Category.comp_id,Functor.map_id] at h₀
  let a := ((G.commShiftIso s).app (F.obj L)).hom.f n
  let x := ((I.commShiftIso s).app L).inv.f n
  let y := ((I.commShiftIso s).app L).hom.f n
  have hId : (((P.mapHomologicalComplex (.up ℤ)).commShiftIso s).inv.app (I.obj L)).f n = 𝟙 _ := rfl
  have hShiftId : ((𝟙 ((F ⋙ G).obj L))⟦s⟧').f n = 𝟙 _ := rfl
  have hh : (((F.commShiftIso s).inv.app L).hom.f n) = a ≫ P.map x := by
    have h' := congrArg (fun (v : (F.obj L⟦s⟧).obj ⟶ (F.obj (L⟦s⟧)).obj) => v.f n) h₀
    simp only [H,Functor.commShiftIso_comp_inv_app,HomologicalComplex.comp_f,
      Functor.mapHomologicalComplex_map_f,HomologicalComplex.id_f,hId,hShiftId] at h'
    change (((F.commShiftIso s).inv.app L).hom.f n) =
      a ≫ 𝟙 _ ≫ (𝟙 _ ≫ P.map x) ≫ 𝟙 _ at h'
    rw [Category.id_comp,Category.id_comp,Category.comp_id] at h'
    exact h'
  have hxy : x ≫ y = 𝟙 _ :=
    congrArg (fun v => v.f n) (((I.commShiftIso s).app L).inv_hom_id)
  change (((F.commShiftIso s).inv.app L).hom.f n) ≫ P.map y = a
  rw [hh,Category.assoc,← P.map_comp,hxy]
  exact (congrArg (a ≫ ·) (P.map_id _)).trans (Category.comp_id a)

theorem cochainMapShiftIntoPushforward_component {D : Type*} [Category D] [Abelian D]
    (P : C ⥤ D) [P.Additive] {K : CochainComplex.Plus D} {L : CochainComplex.Plus C}
    (v : K ⟶ P.mapCochainComplexPlus.obj L) (s n : ℤ) :
    (cochainMapShiftIntoPushforward P s v).hom.f n ≫
      P.map (plusCochainShiftComponentIso L s n).hom =
      (plusCochainShiftComponentIso K s n).hom ≫ v.hom.f (n+s) := by
  let e := ((P.mapCochainComplexPlus).commShiftIso s).inv.app L
  let r := (plusCochainShiftComponentIso L s n).hom
  change ((v⟦s⟧').hom.f n ≫ e.hom.f n) ≫ P.map r = _
  rw [Category.assoc,plusCochainShift_pushforward_component P L s n]
  exact plusCochainShift_map_component v s n

#print axioms plusCochainShift_map_component
#print axioms plusCochainShift_pushforward_component
#print axioms cochainMapShiftIntoPushforward_component

end
end MumfordUpstream.PositiveCochainDerivedDirectImage
