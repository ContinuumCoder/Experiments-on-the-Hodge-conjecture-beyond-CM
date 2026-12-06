import MumfordUpstream.DerivedExactCohomologyFunctor

/-! The canonical exact coefficient functor on derived cohomology
retains the homology comparison of the given cochains. -/

namespace MumfordUpstream.DerivedExactCohomologyFunctor

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Mumford.DeligneIntersectionComplex MumfordUpstream.DerivedExactCohomologyOnComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private abbrev Q (X : Type*) [Category X] [Abelian X] [HasDerivedCategory X] :=
  DerivedCategory.Plus.Q (C := X)
private abbrev H (X : Type*) [Category X] [Abelian X] [HasDerivedCategory X] (n : ℤ) :=
  DerivedCategory.Plus.homologyFunctor X n

theorem derivedExactCohomologyNatIso_inv_app_unit_readout (W : CochainComplex.Plus C) (n : ℤ) :
    let u := @asIso _ _ _ _ (F.rightDerivedFunctorPlusUnit.app W) (isIso_rightDerivedUnit_of_exact F W)
    (derivedExactCohomologyNatIso F n).inv.app ((Q C).obj W) ≫
        (H D n).map u.inv ≫
        (DerivedCategory.homologyFunctorFactors D n).hom.app (F.mapCochainComplexPlus.obj W).obj =
      F.map ((DerivedCategory.homologyFunctorFactors C n).hom.app W.obj) ≫
        ((W.obj.sc n).mapHomologyIso F).inv := by
  intro u
  let R := F.rightDerivedFunctorPlus
  let e := (derivedExactCohomologyNatIso F n).app ((Q C).obj W)
  let a := (DerivedCategory.homologyFunctorFactors C n).app W.obj
  let b := (DerivedCategory.homologyFunctorFactors D n).app (F.mapCochainComplexPlus.obj W).obj
  let d := (W.obj.sc n).mapHomologyIso F
  have he : e.hom = (H D n).map u.inv ≫ b.hom ≫ d.hom ≫ F.map a.inv := by
    let t := derivedExactCohomologyOnComplexIso F W n
    have ht : t.hom = (H D n).map u.inv ≫ b.hom ≫ d.hom := by
      simp only [t,derivedExactCohomologyOnComplexIso,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom]
      rfl
    have h := derivedExactCohomologyNatIso_hom_app_complex F W n
    change e.hom = t.hom ≫ F.map a.inv at h
    rw [h,ht]
    simp only [Category.assoc]
  apply (cancel_mono (d.hom ≫ F.map a.inv)).mp
  change (e.inv ≫ (H D n).map u.inv ≫ b.hom) ≫ (d.hom ≫ F.map a.inv) =
    (F.map a.hom ≫ d.inv) ≫ (d.hom ≫ F.map a.inv)
  simp only [Category.assoc]
  rw [← he,e.inv_hom_id,d.inv_hom_id_assoc,← F.map_comp,a.hom_inv_id,F.map_id]
  rfl

#print axioms derivedExactCohomologyNatIso_inv_app_unit_readout

end
end MumfordUpstream.DerivedExactCohomologyFunctor
