import MumfordUpstream.CurveFamilyCochainAction
import MumfordUpstream.SurfaceCochainShift
import Mumford.LerayShiftTruncation

/-! # The surface family defines a morphism of the actual higher direct images -/

namespace MumfordUpstream.CurveFamilyDerivedAction

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.CurveLerayShift Mumford.LerayShiftTruncation Mumford.RationalLerayEdgeNaturality
open MumfordUpstream.CurveFamilyCochainAction MumfordUpstream.FiniteCoverCochainTrace
open MumfordUpstream.CurveBettiCochainModel MumfordUpstream.SurfaceCochainShift
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev K := Basic.singularCochains Q

local instance (T : TopCat.{0}) : HasDerivedCategory (RationalSheaves T) := HasDerivedCategory.standard _
local instance : HasDerivedCategory R := HasDerivedCategory.standard _

local instance (T : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology T) R := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget R) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (T : TopCat.{0}) : (presheafToSheaf (Opens.grothendieckTopology T) R).Additive :=
  Functor.additive_of_preserves_binary_products _

variable {E X C S : TopCat.{0}} {p : E ⟶ X} (P : FiniteCover p)
  (f : X ⟶ S) (q : E ⟶ C) (g : C ⟶ S) (h : q ≫ g = p ≫ f) (γ : (K E).X 4)

/-- The component on the actual singular cochain presheaves over the
base. -/
def actionPresheafComponent (n : ℕ) :
    (bettiPresheafComplex g).X n ⟶ (bettiPresheafComplex f).X (4 + n) where
  app U := actionDegree P f q g h γ U.unop n
  naturality _ _ r := actionDegree_natural P f q g h γ r.unop n

private theorem actionPresheafComponent_d (hγ : (K E).d 4 5 γ = 0) (n : ℕ) :
    actionPresheafComponent P f q g h γ n ≫ (bettiPresheafComplex f).d (4 + n) (4 + (n + 1)) =
      (bettiPresheafComplex g).d n (n + 1) ≫ actionPresheafComponent P f q g h γ (n + 1) := by
  apply NatTrans.ext
  funext U
  exact actionDegree_d P f q g h γ hγ U.unop n

private abbrev sheafify := presheafToSheaf (Opens.grothendieckTopology S) R

/-- Sheafification of the actual degree-four operation on preimage cochains. -/
def actionSheafComponent (n : ℕ) :
    (bettiSheafComplex g).X n ⟶ (bettiSheafComplex f).X (4 + n) :=
  (sheafify (S := S)).map (actionPresheafComponent P f q g h γ n)

/-- On every actual open, the section map of the sheafified operation
agrees with the original singular cochain map through the sheafification unit. -/
theorem actionSheafComponent_toSheafify (U : Opens S) (n : ℕ) :
    (toSheafify (Opens.grothendieckTopology S) ((bettiPresheafComplex g).X n)).app (op U) ≫
      (actionSheafComponent P f q g h γ n).1.app (op U) =
    actionDegree P f q g h γ U n ≫
      (toSheafify (Opens.grothendieckTopology S) ((bettiPresheafComplex f).X (4+n))).app (op U) := by
  let m := actionPresheafComponent P f q g h γ n
  exact (NatTrans.congr_app ((sheafificationAdjunction (Opens.grothendieckTopology S) R).unit.naturality m)
    (op U)).symm

private theorem actionSheafComponent_d (hγ : (K E).d 4 5 γ = 0) (n : ℕ) :
    actionSheafComponent P f q g h γ n ≫ (bettiSheafComplex f).d (4 + n) (4 + (n + 1)) =
      (bettiSheafComplex g).d n (n + 1) ≫ actionSheafComponent P f q g h γ (n + 1) := by
  have m := congrArg (fun a => (sheafify (S := S)).map a) (actionPresheafComponent_d P f q g h γ hγ n)
  rw [Functor.map_comp, Functor.map_comp] at m
  exact m

include P q h γ in
/-- The actual shifted sheaf complex map represented by pullback, cup
with the surface class, and the finite-cover trace. -/
def actionPlus (hγ : (K E).d 4 5 γ = 0) :
    (bettiPlusComplex g)⟦(-4 : ℤ)⟧ ⟶ bettiPlusComplex f := by
  let F := CochainComplex.Plus.ι (RationalSheaves S)
  let e := (F.commShiftIso (-4 : ℤ)).app (bettiPlusComplex g)
  let m : ((F.obj (bettiPlusComplex g))⟦(-4 : ℤ)⟧) ⟶ F.obj (bettiPlusComplex f) :=
    shiftedMap (bettiSheafComplex g) (bettiSheafComplex f)
      (actionSheafComponent P f q g h γ) (actionSheafComponent_d P f q g h γ hγ)
  exact ⟨e.hom ≫ m⟩

variable [LocallyPathConnectedSpace C] [StronglyLocallyContractibleSpace C] [MetrizableSpace C]
  [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]

/-- The finite-cover surface action on the native derived direct images.
The source is shifted by four and no abstract Leray map is an input. -/
def actionDerived (hγ : (K E).d 4 5 γ = 0)
    (IC : InjectiveResolution (constantRationalSheaf C))
    (IX : InjectiveResolution (constantRationalSheaf X)) :
    (directImageConstant g)⟦(-4 : ℤ)⟧ ⟶ directImageConstant f :=
  let QD := DerivedCategory.Plus.Q (C := RationalSheaves S)
  ((shiftFunctor (DerivedCategory.Plus (RationalSheaves S)) (-4 : ℤ)).mapIso
    (bettiDerivedImageIso g IC)).inv ≫
    ((QD.commShiftIso (-4 : ℤ)).app (bettiPlusComplex g)).inv ≫
    QD.map (actionPlus P f q g h γ hγ) ≫
    (bettiDerivedImageIso f IX).hom

/-- The actual surface action on the first Leray step is degree-one
cohomology of its own map on higher direct images. The source lies in
degree zero and the surface class contributes degree four. -/
theorem actionDerived_firstLeray_degreeOne (hγ : (K E).d 4 5 γ = 0)
    (IC : InjectiveResolution (constantRationalSheaf C))
    (IX : InjectiveResolution (constantRationalSheaf X)) :
    let u := actionDerived P f q g h γ hγ IC IX
    let L := directImageConstant f
    let M := directImageConstant g
    let T := DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)
    let e : (-4 : ℤ) + 5 = 1 := by decide
    (firstStepShiftIso M (-4 : ℤ) 1 5 e).hom ≫
        (rationalHypercohomology S 5).map ((T.truncLT 5).map u) ≫
          (firstStepToDegreeOne S 4).app L =
      shiftedSourceFirstStepToDegreeOne M (-4 : ℤ) 0 4 e ≫
        shiftedDegreeOneMap (-4 : ℤ) 0 4 e u :=
  shiftedFirstStepToDegreeOne_natural (-4 : ℤ) 0 4 (by decide) (actionDerived P f q g h γ hγ IC IX)

#print axioms actionPresheafComponent_d
#print axioms actionSheafComponent_toSheafify
#print axioms actionPlus
#print axioms actionDerived
#print axioms actionDerived_firstLeray_degreeOne

end

end MumfordUpstream.CurveFamilyDerivedAction
