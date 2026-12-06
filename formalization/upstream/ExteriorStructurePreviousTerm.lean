import MumfordUpstream.ExteriorStructureTransport
import MumfordUpstream.TwoTermPreviousRealization

/-! The preceding exterior term has the same literal scalar
transport as the underlying exterior module. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory HomologicalComplex
open Mumford.TwoTermHypercohomology MumfordUpstream.TwoTermResidueSequence
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

private abbrev F (X : Scheme.{0}) := SheafOfModules.toSheaf X.ringCatSheaf
private abbrev d {X : Scheme.{0}} (a : X ⟶ complexBase) := ordinaryExteriorDifferential (Over.mk a) 4

theorem ordinaryExteriorTwoTerm_structureChange_previousTerm {X : Scheme.{0}}
    {a b : X ⟶ complexBase} (h : a = b) :
    (ordinaryExteriorTwoTermStructureChange h).hom.f 4 ≫ (twoTermPreviousTermIso (d b) 5).hom =
      (twoTermPreviousTermIso (d a) 5).hom ≫ (F X).map (exteriorStructureChange h 4) := by
  subst b
  simp only [ordinaryExteriorTwoTermStructureChange,exteriorStructureChange,eqToHom_refl]
  rw [(F X).map_id]
  let e := (twoTermPreviousTermIso (d a) 5).hom
  change 𝟙 _ ≫ e = e ≫ 𝟙 _
  exact (Category.id_comp e).trans (Category.comp_id e).symm

theorem ordinaryExteriorTwoTerm_structureChange_comp_previousTerm {X : Scheme.{0}}
    {a b : X ⟶ complexBase} (h : a = b)
    {K : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X.toTopCat) ℤ}
    (v : (twoTerm (d b) 5).obj ⟶ K)
    (u : (F X).obj (exteriorModuleSheaf (Over.mk b) 4) ⟶ K.X 4)
    (hv : v.f 4 = (twoTermPreviousTermIso (d b) 5).hom ≫ u) :
    ((ordinaryExteriorTwoTermStructureChange h).hom ≫ v).f 4 =
      (twoTermPreviousTermIso (d a) 5).hom ≫ (F X).map (exteriorStructureChange h 4) ≫ u := by
  rw [comp_f,hv,← Category.assoc,ordinaryExteriorTwoTerm_structureChange_previousTerm,Category.assoc]

#print axioms ordinaryExteriorTwoTerm_structureChange_previousTerm
#print axioms ordinaryExteriorTwoTerm_structureChange_comp_previousTerm

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
