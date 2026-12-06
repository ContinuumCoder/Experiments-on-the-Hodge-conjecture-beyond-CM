import MumfordUpstream.ComplexClosedSinglePushforward
import MumfordUpstream.ClosedPushforwardCochainReadout
import MumfordUpstream.ClosedGlobalTopNaturality

/-! Closed single-sheaf cohomology commutes with passage to the
underlying additive sheaf. -/

namespace MumfordUpstream.ComplexClosedSinglePushforward

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.ComplexSheafPushforwardComparison
open MumfordUpstream.ComplexClosedGlobalNormalization
open MumfordUpstream.ClosedComplexModulePushforward
open MumfordUpstream.ClosedZariskiHypercohomology
open MumfordUpstream.ClosedGlobalTopNaturality
open MumfordUpstream.DerivedPushforwardCoefficient
open MumfordUpstream.ZariskiLowDegreeLeray
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3300000
set_option maxRecDepth 12000

private abbrev C := ModuleCat.{0} ℂ
private abbrev B := AddCommGrpCat.{0}
private abbrev UC : C ⥤ B := forget₂ _ _
private abbrev S (X : TopCat.{0}) := X.Sheaf C
private abbrev A (X : TopCat.{0}) := X.Sheaf B
private abbrev U := complexSheafUnderlying
private abbrev Pc {X Y : TopCat.{0}} (i : X ⟶ Y) := TopCat.Sheaf.pushforward C i
private abbrev Pa {X Y : TopCat.{0}} (i : X ⟶ Y) := TopCat.Sheaf.pushforward B i
private abbrev Γc (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) C
private abbrev Γa (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) B

local instance (X : TopCat.{0}) : HasDerivedCategory (S X) := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory C := HasDerivedCategory.standard _
local instance : HasDerivedCategory B := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (Γc X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) C).right_adjoint_additive
local instance (X : TopCat.{0}) : (Γa X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) B).right_adjoint_additive
local instance {X Y : TopCat.{0}} (i : X ⟶ Y) : (Pc i).Additive := ⟨by intros; rfl⟩
local instance {X Y : TopCat.{0}} (i : X ⟶ Y) : (Pa i).Additive := ⟨by intros; rfl⟩
local instance {X Y : TopCat.{0}} (i : X ⟶ Y) : (Pa i).PreservesInjectiveObjects :=
  sheafPushforward_preservesInjectiveObjects i

private abbrev Qc (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := S X)
private abbrev Qa (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev Hc (n : ℤ) := DerivedCategory.Plus.homologyFunctor C n
private abbrev Ha (n : ℤ) := DerivedCategory.Plus.homologyFunctor B n
private abbrev Jc (X : TopCat.{0}) := (Γc X).rightDerivedFunctorPlus
private abbrev Ja (X : TopCat.{0}) := (Γa X).rightDerivedFunctorPlus

variable {X Y : TopCat.{0}} (i : X ⟶ Y) (hi : Topology.IsClosedEmbedding i) (L : S X) (n : ℤ)

/-- The global scalar morphism of a literal single sheaf. -/
def complexUnderlyingSingleReadout (X : TopCat.{0}) (L : S X) (n k : ℤ) :=
  (complexUnderlyingHypercohomologyIso X (boundedSingle L n) k).hom ≫
    (Ha k).map ((Ja X).map ((Qa X).map (boundedSingleMapIso (U X) L n).hom))

def closedComplexSingleGlobalMap :=
  (Jc Y).map ((Qc Y).map (boundedSingleMapIso (Pc i) L n).inv) ≫
    (closedComplexModulePushforwardHypercohomologyIso i hi (boundedSingle L n)).hom

def closedAdditiveSingleGlobalMap :=
  (Ja Y).map ((Qa Y).map (boundedSingleMapIso (Pa i) ((U X).obj L) n).inv) ≫
    (closedPushforwardHypercohomologyIso i hi (boundedSingle ((U X).obj L) n)).hom

private theorem additiveGlobalClosedSingleComparison :
    additiveGlobalPushforwardMap i (boundedSingleMapIso (Pc i) L n).inv ≫
      (Ja X).map ((Qa X).map (boundedSingleMapIso (U X) L n).hom) =
    (Ja Y).map ((Qa Y).map (boundedSingleMapIso (U Y) ((Pc i).obj L) n).hom) ≫
      closedAdditiveSingleGlobalMap i hi L n := by
  let a := (boundedSingleMapIso (Pc i) L n).inv
  let t := (boundedSingleMapIso (U X) L n).hom
  let b := (boundedSingleMapIso (U Y) ((Pc i).obj L) n).hom
  let c := (boundedSingleMapIso (Pa i) ((U X).obj L) n).inv
  let P := Pa i
  let η := P.rightDerivedFunctorPlusUnit
  let θ := (derivedPushSectionsIso P (Γa Y) (Γa X) (additivePushforwardSectionsIso i)).hom
  let I := (U X).mapCochainComplexPlus.obj (boundedSingle L n)
  let K := boundedSingle ((U X).obj L) n
  have hθ : (Ja Y).map (P.rightDerivedFunctorPlus.map ((Qa X).map t)) ≫ θ.app ((Qa X).obj K) =
      θ.app ((Qa X).obj I) ≫ (Ja X).map ((Qa X).map t) := θ.naturality ((Qa X).map t)
  have hη : (Qa Y).map (P.mapCochainComplexPlus.map t) ≫ η.app K =
      η.app I ≫ P.rightDerivedFunctorPlus.map ((Qa X).map t) := η.naturality t
  have ha := underlyingCochain_closedSingle i L n
  unfold closedAdditiveSingleGlobalMap
  rw [closedPushforwardHypercohomologyIso_hom]
  change ((Ja Y).map ((Qa Y).map (underlyingCochainToPushforward i a) ≫ η.app I) ≫ θ.app ((Qa X).obj I)) ≫
      (Ja X).map ((Qa X).map t) =
    (Ja Y).map ((Qa Y).map b) ≫ (Ja Y).map ((Qa Y).map c) ≫ (Ja Y).map (η.app K) ≫ _
  calc
    _ = (Ja Y).map
        ((Qa Y).map (underlyingCochainToPushforward i a) ≫
          η.app I ≫ P.rightDerivedFunctorPlus.map ((Qa X).map t)) ≫ θ.app ((Qa X).obj K) := by
      rw [Category.assoc,← hθ,← (Ja Y).map_comp_assoc,Category.assoc]
    _ = (Ja Y).map ((Qa Y).map (b ≫ c) ≫ η.app K) ≫ θ.app ((Qa X).obj K) := by
      rw [← hη,← (Qa Y).map_comp_assoc,ha]
    _ = _ := by
      rw [(Qa Y).map_comp,(Ja Y).map_comp,(Ja Y).map_comp,Category.assoc,Category.assoc] <;> rfl

theorem closedSingleGlobalMap_underlying (k : ℤ) :
    UC.map ((Hc k).map (closedComplexSingleGlobalMap i hi L n)) ≫
      complexUnderlyingSingleReadout X L n k =
    complexUnderlyingSingleReadout Y ((Pc i).obj L) n k ≫
      (Ha k).map (closedAdditiveSingleGlobalMap i hi L n) := by
  rw [closedComplexSingleGlobalMap,closedComplexHypercohomology_map_hom,complexUnderlyingSingleReadout,
    complexUnderlyingSingleReadout,← Category.assoc,complexUnderlyingHypercohomologyIso_pushforward]
  let e := (complexUnderlyingHypercohomologyIso Y (boundedSingle ((Pc i).obj L) n) k).hom
  let a := additiveGlobalPushforwardMap i (boundedSingleMapIso (Pc i) L n).inv
  let t := (Ja X).map ((Qa X).map (boundedSingleMapIso (U X) L n).hom)
  let b := (Ja Y).map ((Qa Y).map (boundedSingleMapIso (U Y) ((Pc i).obj L) n).hom)
  let c := closedAdditiveSingleGlobalMap i hi L n
  change (e ≫ (Ha k).map a) ≫ (Ha k).map t = (e ≫ (Ha k).map b) ≫ (Ha k).map c
  simp only [Category.assoc]
  exact congrArg (fun m => e ≫ (Ha k).map m)
    (additiveGlobalClosedSingleComparison i hi L n) |> fun h =>
      ((congrArg (e ≫ ·) ((Ha k).map_comp a t).symm).trans h).trans
        (congrArg (e ≫ ·) ((Ha k).map_comp b c))

#print axioms closedSingleGlobalMap_underlying

end
end MumfordUpstream.ComplexClosedSinglePushforward
