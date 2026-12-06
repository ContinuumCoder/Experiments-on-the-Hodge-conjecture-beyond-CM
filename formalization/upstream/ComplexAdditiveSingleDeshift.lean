import MumfordUpstream.ComplexDerivedSectionsShift
import MumfordUpstream.DerivedSingleTransportDeshift

/-! The complex degree-two single sheaf can be read with additive
coefficients by shifting the ordinary degree-zero comparison. -/

namespace MumfordUpstream.ComplexAdditiveSingleDeshift

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.ComplexDerivedSectionsShift MumfordUpstream.DerivedGlobalScalarShift
open MumfordUpstream.DerivedCompositeShift
open MumfordUpstream.DerivedSingleTransportDeshift
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4800000

private abbrev C := ModuleCat.{0} ℂ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev U : C ⥤ Ab := forget₂ _ _
private abbrev F := complexSheafUnderlying
private abbrev S (X : TopCat.{0}) := X.Sheaf C
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev J (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) C
private abbrev G (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) Ab
local instance (X : TopCat.{0}) : HasDerivedCategory (S X) := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory C := HasDerivedCategory.standard _
local instance : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (J X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) C).right_adjoint_additive
local instance (X : TopCat.{0}) : (G X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Ab).right_adjoint_additive
local instance (priority := 2000) {V W : Type*} [Category V] [Category W]
    [Abelian V] [Abelian W] [HasDerivedCategory V] [HasDerivedCategory W] [EnoughInjectives V]
    (M : V ⥤ W) [M.Additive] : M.rightDerivedFunctorPlus.CommShift ℤ := standardRightDerivedCommShift M

private abbrev Fd (X : TopCat.{0}) := (F X).rightDerivedFunctorPlus
private abbrev Jd (X : TopCat.{0}) := (J X).rightDerivedFunctorPlus
private abbrev Gd (X : TopCat.{0}) := (G X).rightDerivedFunctorPlus
private abbrev HA := DerivedCategory.Plus.homologyFunctor Ab
private abbrev HC := DerivedCategory.Plus.homologyFunctor C
private abbrev B (X : TopCat.{0}) (n : ℤ) := Gd X ⋙ HA n
private abbrev D (X : TopCat.{0}) (n : ℤ) := Jd X ⋙ HC n
private abbrev s {X : TopCat.{0}} (L : S X) (a : ℤ) := (DerivedCategory.Plus.singleFunctor (S X) a).obj L
private abbrev q {X : TopCat.{0}} (L : S X) (a : ℤ) :=
  (DerivedCategory.Plus.singleFunctor (A X) a).obj ((F X).obj L)
private abbrev g {X : TopCat.{0}} (L : S X) := rightDerivedSingleTransport (F X) (Iso.refl ((F X).obj L)) 0
private abbrev sa (X : TopCat.{0}) := shiftFunctor (DerivedCategory.Plus (A X)) (-2 : ℤ)
private abbrev sh := shiftFunctor (DerivedCategory.Plus Ab) (-2 : ℤ)
private abbrev tA := ((HA 0).shiftIso (-2 : ℤ) 6 4 (by decide)).hom
private abbrev tC := ((HC 0).shiftIso (-2 : ℤ) 6 4 (by decide)).hom
private abbrev shC {X : TopCat.{0}} (L : S X) :=
  (((DerivedCategory.Plus.singleFunctors (S X)).shiftIso (-2 : ℤ) 2 0 (by decide)).app L).symm
private abbrev shA {X : TopCat.{0}} (L : S X) :=
  (((DerivedCategory.Plus.singleFunctors (A X)).shiftIso (-2 : ℤ) 2 0 (by decide)).app ((F X).obj L)).symm

def complexAdditiveSingleTwoIso {X : TopCat.{0}} (L : S X) : (Fd X).obj (s L 2) ≅ q L 2 :=
  (Fd X).mapIso (shC L) ≪≫ ((Fd X).commShiftIso (-2 : ℤ)).app (s L 0) ≪≫
    (sa X).mapIso (g L) ≪≫ (shA L).symm

theorem complexAdditiveSingleTwoIso_eq_transport {X : TopCat.{0}} (L : S X) :
    complexAdditiveSingleTwoIso L = rightDerivedSingleTransport (F X) (Iso.refl ((F X).obj L)) 2 :=
  (rightDerivedSingleTransport_two_eq_shifted (F X) L).symm

def complexAdditiveDerivedScalarIso (X : TopCat.{0}) (n : ℤ) (L : DerivedCategory.Plus (S X)) :
    (B X n).obj ((Fd X).obj L) ≅ U.obj ((D X n).obj L) :=
  scalarGlobalCohomologyIso (F X) (J X) (G X) U (forgetDerivedSectionsIso X).symm n L

private def additiveDeshift {X : TopCat.{0}} (L : S X) :
    (B X 6).obj ((Fd X).obj ((s L 0)⟦(-2 : ℤ)⟧)) ⟶ (B X 4).obj ((Fd X).obj (s L 0)) :=
  (HA 6).map ((Gd X).map (((Fd X).commShiftIso (-2 : ℤ)).hom.app (s L 0))) ≫
    (HA 6).map (((Gd X).commShiftIso (-2 : ℤ)).hom.app ((Fd X).obj (s L 0))) ≫
    tA.app ((Gd X).obj ((Fd X).obj (s L 0)))

private def additiveDeshiftSingle {X : TopCat.{0}} (L : S X) : (B X 6).obj (q L 2) ⟶ (B X 4).obj (q L 0) :=
  (HA 6).map ((Gd X).map (shA L).hom ≫ ((Gd X).commShiftIso (-2 : ℤ)).hom.app (q L 0)) ≫
    tA.app ((Gd X).obj (q L 0))

/-- Remove the normal degree on the additive line in ordinary derived global sections. -/
abbrev complexUnderlyingSingleDeshift {X : TopCat.{0}} (L : S X) := additiveDeshiftSingle L

/-- The given complex coefficient at degree zero in its additive realization. -/
abbrev complexUnderlyingSingleDegreeZeroTransport {X : TopCat.{0}} (L : S X) := g L

def complexDeshiftSingle {X : TopCat.{0}} (L : S X) : (D X 6).obj (s L 2) ⟶ (D X 4).obj (s L 0) :=
  (HC 6).map ((Jd X).map (shC L).hom ≫ ((Jd X).commShiftIso (-2 : ℤ)).hom.app (s L 0)) ≫
    tC.app ((Jd X).obj (s L 0))

private theorem singleTwoDeshift {X : TopCat.{0}} (L : S X) :
    (B X 6).map (complexAdditiveSingleTwoIso L).hom ≫ additiveDeshiftSingle L ≫ (B X 4).map (g L).inv =
      (B X 6).map ((Fd X).map (shC L).hom) ≫ additiveDeshift L := by
  let K := s L 0
  let e := g L
  let d := shC L
  let z := shA L
  let γ := Gd X
  let h := HA 6
  let c := ((Fd X).commShiftIso (-2 : ℤ)).hom.app K
  let ζ := ((γ.commShiftIso (-2 : ℤ)).hom)
  let f := (Fd X).map d.hom
  have hA : γ.map (f ≫ c ≫ (sa X).map e.hom ≫ z.inv) ≫ (γ.map z.hom ≫ ζ.app (q L 0)) =
      γ.map f ≫ γ.map c ≫ ζ.app ((Fd X).obj K) ≫ sh.map (γ.map e.hom) := by
    simp only [γ.map_comp,Category.assoc,z.inv_hom_id_map_assoc]
    exact congrArg (fun u => γ.map f ≫ γ.map c ≫ u) (ζ.naturality e.hom)
  have ht : h.map (sh.map (γ.map e.hom)) ≫ tA.app (γ.obj (q L 0)) =
      tA.app (γ.obj ((Fd X).obj K)) ≫ (HA 4).map (γ.map e.hom) := tA.naturality _
  change h.map (γ.map (f ≫ c ≫ (sa X).map e.hom ≫ z.inv)) ≫
      h.map (γ.map z.hom ≫ ζ.app (q L 0)) ≫ tA.app (γ.obj (q L 0)) ≫ (HA 4).map (γ.map e.inv) =
    h.map (γ.map f) ≫ h.map (γ.map c) ≫ h.map (ζ.app ((Fd X).obj K)) ≫ tA.app (γ.obj ((Fd X).obj K))
  rw [← h.map_comp_assoc,hA]
  simp only [h.map_comp,Category.assoc]
  rw [reassoc_of% ht,← (HA 4).map_comp,← γ.map_comp,e.hom_inv_id,γ.map_id,(HA 4).map_id]
  exact congrArg (h.map (γ.map f) ≫ h.map (γ.map c) ≫ h.map (ζ.app ((Fd X).obj K)) ≫ ·)
    (Category.comp_id (tA.app (γ.obj ((Fd X).obj K))))

theorem complexAdditiveSingleDeshift {X : TopCat.{0}} (L : S X) :
    (B X 6).map (complexAdditiveSingleTwoIso L).hom ≫ additiveDeshiftSingle L ≫
      (B X 4).map (g L).inv ≫ (complexAdditiveDerivedScalarIso X 4 (s L 0)).hom =
    (complexAdditiveDerivedScalarIso X 6 (s L 2)).hom ≫ U.map (complexDeshiftSingle L) := by
  let k := s L 0
  let y := complexAdditiveDerivedScalarIso X 4 k
  have hs := complexSections_shiftTwo X k
  have hs₀ : additiveDeshift L ≫ y.hom =
      (complexAdditiveDerivedScalarIso X 6 (k⟦(-2 : ℤ)⟧)).hom ≫
        U.map ((HC 6).map (((Jd X).commShiftIso (-2 : ℤ)).hom.app k) ≫ tC.app ((Jd X).obj k)) := by
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans hs)
  let f := (shC L).hom
  let γ := (complexAdditiveDerivedScalarIso X 6 (k⟦(-2 : ℤ)⟧)).hom
  let β := (complexAdditiveDerivedScalarIso X 6 (s L 2)).hom
  let m := (D X 6).map f
  let j := (HC 6).map (((Jd X).commShiftIso (-2 : ℤ)).hom.app k)
  let t := tC.app ((Jd X).obj k)
  have hn : (B X 6).map ((Fd X).map f) ≫ γ = β ≫ U.map m :=
    scalarGlobalCohomologyIso_naturality (F X) (J X) (G X) U (forgetDerivedSectionsIso X).symm 6 f
  calc
    _ = ((B X 6).map ((Fd X).map (shC L).hom) ≫ additiveDeshift L) ≫ y.hom := by
      simp only [Category.assoc]
      exact (congrArg (· ≫ y.hom) (singleTwoDeshift L)).trans (Category.assoc _ _ _)
    _ = (B X 6).map ((Fd X).map f) ≫ γ ≫ U.map (j ≫ t) :=
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hs₀)
    _ = (β ≫ U.map m) ≫ U.map (j ≫ t) :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ U.map (j ≫ t)) hn)
    _ = β ≫ U.map (m ≫ j ≫ t) := (Category.assoc _ _ _).trans
      (congrArg (β ≫ ·) (U.map_comp m (j ≫ t)).symm)
    _ = _ := by
      have hcomp : m ≫ j ≫ t = complexDeshiftSingle L := (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ t) ((HC 6).map_comp ((Jd X).map f) (((Jd X).commShiftIso (-2 : ℤ)).hom.app k)).symm)
      exact congrArg (fun l => β ≫ U.map l) hcomp

#print axioms complexAdditiveSingleDeshift
#print axioms complexAdditiveSingleTwoIso_eq_transport

end
end MumfordUpstream.ComplexAdditiveSingleDeshift
