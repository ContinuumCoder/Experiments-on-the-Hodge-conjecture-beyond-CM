import MumfordUpstream.DerivedExactCohomologyFunctor

/-! The coefficient comparison on an actual cochain retains the
ordinary short-complex comparison on its cycles and homology. -/

namespace MumfordUpstream.DerivedExactCochainReadout

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.DerivedExactCohomologyFunctor MumfordUpstream.DerivedExactCohomologyOnComplex

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

omit [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] in
theorem exactFunctor_mapCyclesIso_inv_iCycles (S : ShortComplex C) :
    (S.mapCyclesIso F).inv ≫ (S.map F).iCycles = F.map S.iCycles := by
  rw [← S.mapCyclesIso_hom_iCycles F,Iso.inv_hom_id_assoc]

omit [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] in
theorem exactFunctor_mapCyclesIso_inv_homologyπ (S : ShortComplex C) :
    (S.mapCyclesIso F).inv ≫ (S.map F).homologyπ = F.map S.homologyπ ≫ (S.mapHomologyIso F).inv := by
  let h := S.homologyData.left
  let k := h.map F
  have h₀ : (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
    rw [h.mapHomologyIso_eq F,h.mapCyclesIso_eq F]
    change (S.map F).homologyπ ≫ (k.homologyIso.hom ≫ F.map h.homologyIso.inv) =
      (k.cyclesIso.hom ≫ F.map h.cyclesIso.inv) ≫ F.map S.homologyπ
    rw [← Category.assoc (S.map F).homologyπ,k.homologyπ_comp_homologyIso_hom]
    simp only [Category.assoc]
    change k.cyclesIso.hom ≫ F.map h.π ≫ F.map h.homologyIso.inv =
      k.cyclesIso.hom ≫ F.map h.cyclesIso.inv ≫ F.map S.homologyπ
    rw [← F.map_comp,← F.map_comp,h.π_comp_homologyIso_inv]
  apply (cancel_mono (S.mapHomologyIso F).hom).mp
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,h₀,Iso.inv_hom_id_assoc]

private abbrev Q (A : Type*) [Category A] [Abelian A] [HasDerivedCategory A] := DerivedCategory.Plus.Q (C := A)

theorem derivedExactCohomologyNatIso_inv_cochain (K : CochainComplex.Plus C) (n : ℤ) :
    let u := @asIso _ _ _ _ (F.rightDerivedFunctorPlusUnit.app K) (isIso_rightDerivedUnit_of_exact F K)
    (derivedExactCohomologyNatIso F n).inv.app ((Q C).obj K) ≫
      (DerivedCategory.Plus.homologyFunctor D n).map u.inv ≫
      (DerivedCategory.homologyFunctorFactors D n).hom.app (F.mapCochainComplexPlus.obj K).obj =
    F.map ((DerivedCategory.homologyFunctorFactors C n).hom.app K.obj) ≫ ((K.obj.sc n).mapHomologyIso F).inv := by
  dsimp only
  let e := (derivedExactCohomologyNatIso F n).app ((Q C).obj K)
  let a := (DerivedCategory.homologyFunctorFactors C n).app K.obj
  let b := (DerivedCategory.homologyFunctorFactors D n).app (F.mapCochainComplexPlus.obj K).obj
  let c := (K.obj.sc n).mapHomologyIso F
  let u := @asIso _ _ _ _ (F.rightDerivedFunctorPlusUnit.app K) (isIso_rightDerivedUnit_of_exact F K)
  let H := DerivedCategory.Plus.homologyFunctor D n
  have he : e = (H.mapIso u.symm ≪≫ b ≪≫ c) ≪≫ F.mapIso a.symm := by
    apply Iso.ext
    exact derivedExactCohomologyNatIso_hom_app_complex F K n
  change e.inv ≫ H.map u.inv ≫ b.hom = F.map a.hom ≫ c.inv
  rw [he]
  simp only [Iso.trans_inv,Functor.mapIso_inv,Iso.symm_inv,Category.assoc,← H.map_comp_assoc,
    u.hom_inv_id,H.map_id,Category.id_comp]
  exact (congrArg (F.map a.hom ≫ c.inv ≫ ·) b.inv_hom_id).trans
    (congrArg (F.map a.hom ≫ ·) (Category.comp_id c.inv))

#print axioms derivedExactCohomologyNatIso_inv_cochain

theorem mapCyclesIso_inv_iCycles (S : ShortComplex C) :
    (S.mapCyclesIso F).inv ≫ (S.map F).iCycles = F.map S.iCycles :=
  exactFunctor_mapCyclesIso_inv_iCycles F S

theorem mapCyclesIso_inv_homologyπ (S : ShortComplex C) :
    (S.mapCyclesIso F).inv ≫ (S.map F).homologyπ = F.map S.homologyπ ≫ (S.mapHomologyIso F).inv :=
  exactFunctor_mapCyclesIso_inv_homologyπ F S

#print axioms mapCyclesIso_inv_iCycles
#print axioms mapCyclesIso_inv_homologyπ

end
end MumfordUpstream.DerivedExactCochainReadout
