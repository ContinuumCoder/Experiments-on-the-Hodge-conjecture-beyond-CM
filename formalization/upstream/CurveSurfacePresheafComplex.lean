import MumfordUpstream.CurveSurfaceOpenCochainSquare
import OAI.AlgebraicTopology.Cohomology.Singular.Stalk

/-! The degree-four surface operator before and after sheafification or
evaluation on a parameter open. -/

namespace MumfordUpstream.CurveSurfacePresheafComplex

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex Functor
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.CurveBettiCochainModel MumfordUpstream.CurveFamilyCochainAction
open MumfordUpstream.CurveFamilyDerivedAction MumfordUpstream.CurveSurfaceOpenCochainSquare
open MumfordUpstream.SurfaceCochainShift MumfordUpstream.SurfaceCochainShiftMap
open MumfordUpstream.FiniteCoverCochainTrace
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev R := ModuleCat.{0} ℚ
private abbrev K := Basic.singularCochains Q
private abbrev e := ComplexShape.embeddingUpNat
private abbrev k := (-4 : ℤ)
private abbrev PC (S : TopCat.{0}) := S.Presheaf R
private abbrev SC (S : TopCat.{0}) := RationalSheaves S
private abbrev Sh (S : TopCat.{0}) := presheafToSheaf (Opens.grothendieckTopology S) R

local instance (S : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology S) R := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget R) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (S : TopCat.{0}) : (Sh S).Additive := Functor.additive_of_preserves_binary_products _

variable {E X C S : TopCat.{0}} {p : E ⟶ X} (P : FiniteCover p)
  (f : X ⟶ S) (q : E ⟶ C) (g : C ⟶ S) (h : q ≫ g = p ≫ f)
  (γ : (K E).X 4) (hγ : (K E).d 4 5 γ = 0)

private abbrev Bp {A : TopCat.{0}} (f : A ⟶ S) := bettiPresheafComplex f
private abbrev Bs {A : TopCat.{0}} (f : A ⟶ S) := bettiSheafComplex f

include hγ in
private theorem presheafComposition_d (n : ℕ) :
    actionPresheafComponent P f q g h γ n ≫ (Bp f).d (4+n) (4+(n+1)) =
      (Bp g).d n (n+1) ≫ actionPresheafComponent P f q g h γ (n+1) := by
  apply NatTrans.ext
  funext U
  exact actionDegree_d P f q g h γ hγ U.unop n

/-- The surface operation on the original singular cochain presheaves. -/
def presheafShiftedAction : ((Bp g).extend e)⟦k⟧ ⟶ (Bp f).extend e :=
  shiftedMap (Bp g) (Bp f) (actionPresheafComponent P f q g h γ) (presheafComposition_d P f q g h γ hγ)

/-- The same operation on the original sheafified cochains, before
passing to the derived category. -/
def sheafShiftedAction : ((Bs g).extend e)⟦k⟧ ⟶ (Bs f).extend e :=
  (((CochainComplex.Plus.ι (SC S)).commShiftIso k).inv.app (bettiPlusComplex g)) ≫
    (actionPlus P f q g h γ hγ).hom

private abbrev F (U : Opens S) := Stalk.presheafSectionFunctor (R := ℚ) U
private abbrev FZ (U : Opens S) := (F U).mapHomologicalComplex (.up ℤ)
private abbrev ShZ (S : TopCat.{0}) := (Sh S).mapHomologicalComplex (.up ℤ)

/-- Evaluation on an actual open returns the native specified operation
on that open, respecting the cochain shift. -/
theorem eval_presheafShiftedAction (U : Opens S) :
    (FZ U).map (presheafShiftedAction P f q g h γ hγ) ≫ (mapExtendCanonicalIso (F U) (Bp f) e).hom =
      ((FZ U).commShiftIso k).hom.app ((Bp g).extend e) ≫
      (shiftFunctor _ k).map (mapExtendCanonicalIso (F U) (Bp g) e).hom ≫
        openActionShifted P f q g h γ hγ U :=
  map_shiftedMap (F U) (actionPresheafComponent P f q g h γ) (presheafComposition_d P f q g h γ hγ)

/-- The exact presheaf operation yields the original sheaf complex
operation by sheafification, including all shift identifications. -/
theorem sheafify_presheafShiftedAction :
    (ShZ S).map (presheafShiftedAction P f q g h γ hγ) ≫ (mapExtendCanonicalIso (Sh S) (Bp f) e).hom =
      ((ShZ S).commShiftIso k).hom.app ((Bp g).extend e) ≫
      (shiftFunctor _ k).map (mapExtendCanonicalIso (Sh S) (Bp g) e).hom ≫
        sheafShiftedAction P f q g h γ hγ := by
  have H := map_shiftedMap (Sh S) (actionPresheafComponent P f q g h γ)
    (presheafComposition_d P f q g h γ hγ)
  let J := ((CochainComplex.Plus.ι (SC S)).commShiftIso k).app (bettiPlusComplex g)
  have hD (n : ℕ) :
      actionSheafComponent P f q g h γ n ≫ (Bs f).d (4+n) (4+(n+1)) =
        (Bs g).d n (n+1) ≫ actionSheafComponent P f q g h γ (n+1) := by
    have hN := congrArg (fun m => (Sh S).map m) (presheafComposition_d P f q g h γ hγ n)
    rw [Functor.map_comp, Functor.map_comp] at hN
    exact hN
  let N := shiftedMap (Bs g) (Bs f) (actionSheafComponent P f q g h γ) hD
  have hAction : (actionPlus P f q g h γ hγ).hom = J.hom ≫ N := rfl
  have hcancel : sheafShiftedAction P f q g h γ hγ = N := by
    change J.inv ≫ (actionPlus P f q g h γ hγ).hom = N
    rw [hAction]
    exact J.inv_hom_id_assoc N
  exact H.trans (congrArg (fun v => ((ShZ S).commShiftIso k).hom.app ((Bp g).extend e) ≫
    (shiftFunctor _ k).map (mapExtendCanonicalIso (Sh S) (Bp g) e).hom ≫ v) hcancel.symm)

#print axioms eval_presheafShiftedAction
#print axioms sheafify_presheafShiftedAction

end
end MumfordUpstream.CurveSurfacePresheafComplex
