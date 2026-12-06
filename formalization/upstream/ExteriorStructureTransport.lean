import MumfordUpstream.AlgebraicExteriorOpenPushforward
import MumfordUpstream.OrdinaryExteriorTwoTerm

/-! Exterior restriction under an equality of structural maps to ℂ. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory HomologicalComplex
open Mumford.TwoTermHypercohomology
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

/-- The exterior coefficient map associated with a literal equality of
structure morphisms on the same scheme. -/
def exteriorStructureChange {X : Scheme.{0}} {a b : X ⟶ complexBase} (h : a = b) (q : ℕ) :
    exteriorModuleSheaf (Over.mk a) q ⟶ exteriorModuleSheaf (Over.mk b) q :=
  eqToHom (congrArg (fun r : X ⟶ complexBase =>
    (show X.Modules from exteriorModuleSheaf (Over.mk r) q)) h)

private abbrev overMap {X Y : Scheme.{0}} (f : X ⟶ Y) (s : Y ⟶ complexBase) :
    Over.mk (f ≫ s) ⟶ Over.mk s := Over.homMk f rfl

/-- The morphism over the base determined by an underlying scheme map. -/
abbrev exteriorRestrictionOverMap {X Y : Scheme.{0}} (f : X ⟶ Y) (s : Y ⟶ complexBase) :
    Over.mk (f ≫ s) ⟶ Over.mk s := overMap f s

theorem exteriorModuleSheafToPushforward_structureChange {X Y : Scheme.{0}} (f : X ⟶ Y)
    {a b : Y ⟶ complexBase} (h : a = b) (q : ℕ) :
    exteriorModuleSheafToPushforward (overMap f a) q ≫
      (Scheme.Modules.pushforward f).map (exteriorStructureChange (congrArg (f ≫ ·) h) q) =
    exteriorStructureChange h q ≫ exteriorModuleSheafToPushforward (overMap f b) q := by
  subst b
  simp only [exteriorStructureChange,eqToHom_refl,Category.id_comp]
  rw [(Scheme.Modules.pushforward f).map_id]
  exact Category.comp_id (exteriorModuleSheafToPushforward (overMap f a) q)

theorem exteriorModuleSheafToPushforward_structureChange_of_factor {X Y : Scheme.{0}} (f : X ⟶ Y)
    {a b : Y ⟶ complexBase} (h : a = b) (q : ℕ) (N : Y.Modules)
    (r : exteriorModuleSheaf (Over.mk a) q ⟶ N)
    (s : N ⟶ (Scheme.Modules.pushforward f).obj (exteriorModuleSheaf (Over.mk (f ≫ a)) q))
    (hFactor : r ≫ s = exteriorModuleSheafToPushforward (overMap f a) q) :
    r ≫ (s ≫ (Scheme.Modules.pushforward f).map (exteriorStructureChange (congrArg (f ≫ ·) h) q)) =
      exteriorStructureChange h q ≫ exteriorModuleSheafToPushforward (overMap f b) q := by
  subst b
  simp only [exteriorStructureChange,eqToHom_refl,Category.id_comp]
  rw [(Scheme.Modules.pushforward f).map_id, Category.comp_id]
  exact hFactor

private abbrev F (X : Scheme.{0}) := SheafOfModules.toSheaf X.ringCatSheaf
private abbrev M {X : Scheme.{0}} (a : X ⟶ complexBase) := (F X).obj (exteriorModuleSheaf (Over.mk a) 5)
private abbrev S (X : Scheme.{0}) := TopCat.Sheaf AddCommGrpCat.{0} X.toTopCat
private abbrev d {X : Scheme.{0}} (a : X ⟶ complexBase) := ordinaryExteriorDifferential (Over.mk a) 4

abbrev ordinaryExteriorTwoTermLastHom {X : Scheme.{0}} (a : X ⟶ complexBase) :=
  (lastTermInclusion (d a) 5).hom

abbrev ordinaryExteriorTwoTermLastIso {X : Scheme.{0}} (a : X ⟶ complexBase) :=
  singleObjXSelf (.up ℤ) 5 (M a)

def ordinaryExteriorTwoTermStructureChange {X : Scheme.{0}} {a b : X ⟶ complexBase}
    (h : a = b) : twoTerm (d a) 5 ⟶ twoTerm (d b) 5 :=
  eqToHom (congrArg (fun t : X ⟶ complexBase =>
    (show CochainComplex.Plus (S X) from twoTerm (d t) 5)) h)

/-- The last term of the two-term ordinary complex has the same
structure transport as the original exterior module. -/
theorem ordinaryExteriorTwoTerm_structureChange_lastTerm {X : Scheme.{0}}
    {a b : X ⟶ complexBase} (h : a = b) :
    (lastTermInclusion (d a) 5 ≫ ordinaryExteriorTwoTermStructureChange h).hom.f 5 =
    (singleObjXSelf (.up ℤ) 5 (M a)).hom ≫ (F X).map (exteriorStructureChange h 5) ≫
      (singleObjXSelf (.up ℤ) 5 (M b)).inv ≫ (lastTermInclusion (d b) 5).hom.f 5 := by
  subst b
  simp only [ordinaryExteriorTwoTermStructureChange,exteriorStructureChange,eqToHom_refl,Category.comp_id]
  rw [(F X).map_id,Category.id_comp,Iso.hom_inv_id_assoc]

#print axioms exteriorModuleSheafToPushforward_structureChange
#print axioms ordinaryExteriorTwoTerm_structureChange_lastTerm

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
