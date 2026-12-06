import MumfordUpstream.ClosedOpenModuleDirectImage
import MumfordUpstream.CubicWitnessLogToRegularAnalyticTerms

/-! A square of algebraic module maps remains commutative after the
open-extension unit and the analytification unit. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3700000

variable {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  (f : X ⟶ Y) [IsOpenImmersion f.left]

private abbrev E := Scheme.Modules.restrictFunctor f.left
private abbrev P := Scheme.Modules.pushforward f.left
private abbrev a := Scheme.Modules.restrictAdjunction f.left
private abbrev L := StructureMorphism.algebraicModuleHolomorphicAnalytification X
private abbrev R := StructureMorphism.holomorphicModuleDirectImage X
private abbrev b := StructureMorphism.holomorphicModuleAnalytificationAdjunction X
private abbrev η := (b (X := X)).unit
private abbrev F := SheafOfModules.toSheaf Y.left.ringCatSheaf

theorem analytifyOpenModuleSquare {M N : Y.left.Modules} {S T : X.left.Modules}
    (m : M ⟶ N) (e : (E f).obj M ⟶ S) (r : S ⟶ T) (d : (E f).obj N ⟶ T)
    (h : e ≫ r = (E f).map m ≫ d) :
    (F (Y := Y)).map
        ((a f).homEquiv _ _ e ≫ (P f).map (η.app S) ≫ (P f).map (R.map (L.map r))) =
      (F (Y := Y)).map (m ≫ (a f).homEquiv _ _ d ≫ (P f).map (η.app T)) := by
  apply congrArg (F (Y := Y)).map
  have hη : η.app S ≫ R.map (L.map r) = r ≫ η.app T := (η.naturality r).symm
  rw [← (P f).map_comp, hη,(P f).map_comp,← Category.assoc,
    ← (a f).homEquiv_naturality_right e r,h,(a f).homEquiv_naturality_left m d,
    Category.assoc]

set_option linter.defProp false in
def analytifyOpenModuleSquare_of_relation {M N : Y.left.Modules} {S T : X.left.Modules}
    {m : M ⟶ N} {e : (E f).obj M ⟶ S} {r : S ⟶ T} {d : (E f).obj N ⟶ T}
    (h : e ≫ r = (E f).map m ≫ d) :=
  analytifyOpenModuleSquare f m e r d h

private abbrev U :=
  SheafOfModules.toSheaf.{0} (StructureMorphism.analyticHolomorphicStructureSheaf X)
private abbrev Q := TopCat.Sheaf.pushforward AddCommGrpCat.{0}
  (Analytification.Base.analytificationMap X ≫ f.left.base)

theorem analytifyOpenModuleSquare_forget {M N : Y.left.Modules} {S T : X.left.Modules}
    {m : M ⟶ N} {e : (E f).obj M ⟶ S} {r : S ⟶ T} {d : (E f).obj N ⟶ T}
    (h : e ≫ r = (E f).map m ≫ d) :
    (F (Y := Y)).map ((a f).homEquiv _ _ e ≫ (P f).map (η.app S)) ≫
      (Q f).map (U.map (L.map r)) =
      (F (Y := Y)).map (m ≫ (a f).homEquiv _ _ d ≫ (P f).map (η.app T)) := by
  change (F (Y := Y)).map ((a f).homEquiv _ _ e ≫ (P f).map (η.app S)) ≫
    (F (Y := Y)).map ((P f).map (R.map (L.map r))) = _
  rw [← (F (Y := Y)).map_comp,Category.assoc]
  exact analytifyOpenModuleSquare f m e r d h

#print axioms analytifyOpenModuleSquare

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
