import MumfordUpstream.DerivedSingleShiftOne

/-! Derived single transport obtained from the direct-image unit
respects the standard one-step shift. -/

namespace MumfordUpstream.DerivedSingleTransportShiftOne

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MumfordUpstream.CochainSingleTransportShiftOne MumfordUpstream.DerivedSingleShiftOne

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] (L : C)

private abbrev Q (A : Type*) [Category A] [Abelian A] [HasDerivedCategory A] := DerivedCategory.Plus.Q (C := A)
private abbrev P := F.mapCochainComplexPlus
private abbrev R := F.rightDerivedFunctorPlus
private abbrev CSh (A : Type*) [Category A] [Abelian A] := shiftFunctor (CochainComplex.Plus A) (1 : ℤ)
private abbrev DSh (A : Type*) [Category A] [Abelian A] [HasDerivedCategory A] :=
  shiftFunctor (DerivedCategory.Plus A) (1 : ℤ)
private abbrev A₁ := boundedSingleObject L 1
private abbrev A₂ := boundedSingleObject L 2
private abbrev B₁ := boundedSingleObject (F.obj L) 1
private abbrev B₂ := boundedSingleObject (F.obj L) 2
private abbrev u := F.rightDerivedFunctorPlusUnit

theorem singleTransport_shiftOne
    (a₁ : (R F).obj ((Q C).obj (A₁ L)) ≅ (Q D).obj (B₁ F L))
    (a₂ : (R F).obj ((Q C).obj (A₂ L)) ≅ (Q D).obj (B₂ F L))
    (h₁ : (u F).app (A₁ L) ≫ a₁.hom = (Q D).map (boundedSingleMap F L 1).hom)
    (h₂ : (u F).app (A₂ L) ≫ a₂.hom = (Q D).map (boundedSingleMap F L 2).hom)
    (hUnit : IsIso ((u F).app ((CSh C).obj (A₂ L)))) :
    (R F).map (derivedSingleShiftOne L).hom ≫ a₁.hom =
      ((R F).commShiftIso (1 : ℤ)).hom.app ((Q C).obj (A₂ L)) ≫
        (DSh D).map a₂.hom ≫ (derivedSingleShiftOne (F.obj L)).hom := by
  let x := boundedSingleShift L
  let y := boundedSingleShift (F.obj L)
  let xd := derivedSingleShiftOne L
  let yd := derivedSingleShiftOne (F.obj L)
  let t₁ := boundedSingleMap F L 1
  let t₂ := boundedSingleMap F L 2
  let g := ((P F).commShiftIso (1 : ℤ)).hom.app (A₂ L)
  let c := ((Q C).commShiftIso (1 : ℤ)).hom.app (A₂ L)
  let d := ((Q D).commShiftIso (1 : ℤ)).hom
  let s := ((R F).commShiftIso (1 : ℤ)).hom.app ((Q C).obj (A₂ L))
  let u₁ := (u F).app (A₁ L)
  let u₂ := (u F).app (A₂ L)
  let u' := (u F).app ((CSh C).obj (A₂ L))
  let e := u' ≫ (R F).map c
  letI : IsIso u' := hUnit
  letI : IsIso e := by dsimp only [e,c]; infer_instance
  have hC : c ≫ xd.hom = (Q C).map x.hom := derivedSingleShiftOne_hom_eq L
  have hD : d.app (B₂ F L) ≫ yd.hom = (Q D).map y.hom := derivedSingleShiftOne_hom_eq (F.obj L)
  have hN : (Q D).map ((P F).map x.hom) ≫ u₁ =
      u' ≫ (R F).map ((Q C).map x.hom) := (u F).naturality x.hom
  have hShift : (Q D).map ((CSh D).map t₂.hom) ≫ d.app (B₂ F L) =
      d.app ((P F).obj (A₂ L)) ≫ (DSh D).map ((Q D).map t₂.hom) := d.naturality t₂.hom
  have hu : (Q D).map g ≫ d.app ((P F).obj (A₂ L)) ≫ (DSh D).map u₂ = e ≫ s := by
    have h := NatTrans.shift_app_comm (u F) (1 : ℤ) (A₂ L)
    simp only [Functor.commShiftIso_comp_hom_app] at h
    change ((Q D).map g ≫ d.app ((P F).obj (A₂ L))) ≫ (DSh D).map u₂ =
      u' ≫ (R F).map c ≫ s at h
    exact (Category.assoc _ _ _).symm.trans (h.trans (Category.assoc _ _ _).symm)
  have hLeft : e ≫ (R F).map xd.hom ≫ a₁.hom =
      (Q D).map ((P F).map x.hom ≫ t₁.hom) := by
    change (u' ≫ (R F).map c) ≫ (R F).map xd.hom ≫ a₁.hom = _
    rw [Category.assoc,← (R F).map_comp_assoc,hC,
      ← Category.assoc u',← hN,Category.assoc,h₁,← (Q D).map_comp]
  have hRight : e ≫ s ≫ (DSh D).map a₂.hom ≫ yd.hom =
      (Q D).map (g ≫ (CSh D).map t₂.hom ≫ y.hom) := by
    rw [← Category.assoc e s,← hu]
    simp only [Category.assoc]
    rw [← (DSh D).map_comp_assoc u₂, h₂,
      ← Category.assoc (d.app ((P F).obj (A₂ L))),← hShift,Category.assoc,hD]
    simp only [(Q D).map_comp,Category.assoc]
  exact (cancel_epi e).mp (hLeft.trans
    ((congrArg ((Q D).map) (boundedSingleMap_shiftOne F L)).trans hRight.symm))

#print axioms singleTransport_shiftOne

end
end MumfordUpstream.DerivedSingleTransportShiftOne
