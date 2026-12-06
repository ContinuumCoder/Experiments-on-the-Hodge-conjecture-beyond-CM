import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.StructureMorphism
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.CategoryTheory.Limits.Final

/-! Free generators under the actual algebraic-to-holomorphic module
analytification, normalized by its ringed adjunction unit. -/

namespace MumfordUpstream.HolomorphicFreeModuleGenerators

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

private theorem opensMap_final {X Y : TopCat.{0}} (p : X ⟶ Y) : (Opens.map p).Final := by
  constructor
  intro U
  have he : (Opens.map p).obj (⊤ : Opens Y) = (⊤ : Opens X) := rfl
  let t : StructuredArrow U (Opens.map p) := StructuredArrow.mk (homOfLE (show U ≤
    (Opens.map p).obj ⊤ by rw [he]; exact le_top))
  apply isConnected_of_isTerminal (x := t)
  letI : ∀ S, Unique (S ⟶ t) := fun S =>
    ⟨⟨StructuredArrow.homMk (homOfLE (show S.right ≤ (⊤ : Opens Y) from le_top))
      (Subsingleton.elim _ _)⟩, fun _ => StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩
  exact IsTerminal.ofUnique t

variable (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom]

private abbrev A := X.left.ringCatSheaf
private abbrev H := Holomorphic.StructureMorphism.analyticHolomorphicStructureSheaf X
private abbrev L := Holomorphic.StructureMorphism.algebraicModuleHolomorphicAnalytification X
private abbrev G := Holomorphic.StructureMorphism.holomorphicModuleDirectImage X
private abbrev F := Opens.map (Analytification.Base.analytificationMap X)
private abbrev φ := Holomorphic.StructureMorphism.algebraicToHolomorphicStructureSheaf X
private abbrev adj := Holomorphic.StructureMorphism.holomorphicModuleAnalytificationAdjunction X

local instance holomorphicOpenMap_final : (F X).Final := opensMap_final _

/-- Analytification carries the actual free module sheaf to the free module
sheaf on the same generators. -/
def analyticFreeModuleIso (I : Type) :
    (L X).obj (SheafOfModules.free (R := A X) I) ≅ SheafOfModules.free (R := H X) I :=
  SheafOfModules.pullbackObjFreeIso (φ X) I

private def unitComparison : (L X).obj (SheafOfModules.unit (A X)) ⟶ SheafOfModules.unit (H X) :=
  SheafOfModules.pullbackObjUnitToUnit (φ X)

/-- The algebraic free generator goes to the actual analytic generator
under the normalized adjunction unit, on the given open. -/
theorem analyticFreeModuleIso_generator {I : Type} (i : I) (U : X.left.Opens) :
    (analyticFreeModuleIso X I).hom.val.app (op ((F X).obj U))
      (((adj X).unit.app (SheafOfModules.free (R := A X) I)).val.app (op U)
        ((SheafOfModules.freeSection (R := A X) i).val (op U))) =
      (SheafOfModules.freeSection (R := H X) i).val (op ((F X).obj U)) := by
  let a : SheafOfModules.unit (A X) ⟶ SheafOfModules.free (R := A X) I := SheafOfModules.ιFree i
  let b : SheafOfModules.unit (H X) ⟶ SheafOfModules.free (R := H X) I := SheafOfModules.ιFree i
  let e := analyticFreeModuleIso X I
  have he : (L X).map a ≫ e.hom = unitComparison X ≫ b :=
    SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom (φ X) i
  have hUnit : (adj X).unit.app (SheafOfModules.unit (A X)) ≫
      (G X).map (unitComparison X) = SheafOfModules.unitToPushforwardObjUnit (φ X) :=
    ((adj X).homEquiv_unit _ _ (unitComparison X)).symm.trans
      (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit (φ X))
  have h := calc
    a ≫ (adj X).unit.app (SheafOfModules.free (R := A X) I) ≫ (G X).map e.hom =
      (adj X).unit.app (SheafOfModules.unit (A X)) ≫
        (G X).map ((L X).map a ≫ e.hom) := by
          have hN : a ≫ (adj X).unit.app (SheafOfModules.free (R := A X) I) =
              (adj X).unit.app (SheafOfModules.unit (A X)) ≫ (G X).map ((L X).map a) :=
            (adj X).unit.naturality a
          rw [← Category.assoc,hN, Category.assoc,Functor.map_comp]
    _ = SheafOfModules.unitToPushforwardObjUnit (φ X) ≫ (G X).map b := by
          rw [he,Functor.map_comp,← Category.assoc,hUnit]
  have hh := congrArg (fun u => u.val.app (op U) (1 : Γ(X.left,U))) h
  change (analyticFreeModuleIso X I).hom.val.app (op ((F X).obj U))
      (((adj X).unit.app (SheafOfModules.free (R := A X) I)).val.app (op U)
        ((SheafOfModules.freeSection (R := A X) i).val (op U))) =
      b.val.app (op ((F X).obj U)) ((φ X).hom.app (op U) 1) at hh
  rw [map_one] at hh
  exact hh

#print axioms analyticFreeModuleIso_generator

end
end MumfordUpstream.HolomorphicFreeModuleGenerators
