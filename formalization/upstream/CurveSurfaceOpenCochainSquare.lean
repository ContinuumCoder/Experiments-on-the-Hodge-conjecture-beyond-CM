import MumfordUpstream.CurveFamilyDerivedAction
import MumfordUpstream.SurfaceCochainShiftMap

/-! # The actual surface operation in the complexes of open sections -/

namespace MumfordUpstream.CurveSurfaceOpenCochainSquare

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.CurveFamilyDerivedAction MumfordUpstream.CurveFamilyCochainAction
open MumfordUpstream.CurveBettiCochainModel MumfordUpstream.FiniteCoverCochainTrace
open MumfordUpstream.SurfaceCochainShift MumfordUpstream.SurfaceCochainShiftMap
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget
open OAI.Algebra.Homology.MapExtend.HomologicalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev K := Basic.singularCochains Q
private abbrev E₀ := ComplexShape.embeddingUpNat

local instance (S : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology S) R := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget R) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (S : TopCat.{0}) : (presheafToSheaf (Opens.grothendieckTopology S) R).Additive :=
  Functor.additive_of_preserves_binary_products _

variable {E X C S : TopCat.{0}} {p : E ⟶ X} (P : FiniteCover p)
  (f : X ⟶ S) (q : E ⟶ C) (g : C ⟶ S) (h : q ≫ g = p ≫ f)
  (γ : (K E).X 4) (hγ : (K E).d 4 5 γ = 0)

private abbrev localK {A : TopCat.{0}} (x : A ⟶ S) (U : Opens S) := K (TopCat.of ((Opens.map x).obj U))
private abbrev sheafK {A : TopCat.{0}} (x : A ⟶ S) := bettiSheafComplex x
private abbrev F (U : Opens S) := rationalSheafSections U
private abbrev FN (U : Opens S) := (F U).mapHomologicalComplex (.up ℕ)
private abbrev FZ (U : Opens S) := (F U).mapHomologicalComplex (.up ℤ)

include hγ in
private theorem actualSheafComponent_d (n : ℕ) :
    actionSheafComponent P f q g h γ n ≫ (sheafK f).d (4+n) (4+(n+1)) =
      (sheafK g).d n (n+1) ≫ actionSheafComponent P f q g h γ (n+1) := by
  let Sh := presheafToSheaf (Opens.grothendieckTopology S) R
  have hn : actionPresheafComponent P f q g h γ n ≫ (bettiPresheafComplex f).d (4+n) (4+(n+1)) =
      (bettiPresheafComplex g).d n (n+1) ≫ actionPresheafComponent P f q g h γ (n+1) := by
    apply NatTrans.ext
    funext U
    exact actionDegree_d P f q g h γ hγ U.unop n
  have hn' := congrArg (fun a => Sh.map a) hn
  rw [Functor.map_comp, Functor.map_comp] at hn'
  exact hn'

/-- The actual degree-four operation as a map of shifted open Betti complexes. -/
def openActionShifted (U : Opens S) :
    ((localK g U).extend E₀)⟦(-4 : ℤ)⟧ ⟶ (localK f U).extend E₀ :=
  shiftedMap (localK g U) (localK f U) (actionDegree P f q g h γ U) (actionDegree_d P f q g h γ hγ U)

private abbrev m := shiftedMap (sheafK g) (sheafK f) (actionSheafComponent P f q g h γ)
  (actualSheafComponent_d P f q g h γ hγ)

/-- Under the actual bounded-below inclusion, the chosen derived operation
is represented by the same specified map of extended sheaf complexes. -/
theorem actionPlus_hom_eq :
    (actionPlus P f q g h γ hγ).hom =
      (((CochainComplex.Plus.ι (RationalSheaves S)).commShiftIso (-4 : ℤ)).app (bettiPlusComplex g)).hom ≫
      m P f q g h γ hγ := rfl

/-- Taking actual sections of the sheafified action gives the original
singular-cochain operation after the sheafification and shift comparisons. -/
theorem openActionShifted_square (U : Opens S) :
    (shiftFunctor _ (-4 : ℤ)).map (extendMap (bettiSectionMap g U) E₀) ≫
      (shiftFunctor _ (-4 : ℤ)).map (mapExtendCanonicalIso (F U) (sheafK g) E₀).inv ≫
      ((FZ U).commShiftIso (-4 : ℤ)).inv.app ((sheafK g).extend E₀) ≫
      (FZ U).map (m P f q g h γ hγ) ≫ (mapExtendCanonicalIso (F U) (sheafK f) E₀).hom =
    openActionShifted P f q g h γ hγ U ≫ extendMap (bettiSectionMap f U) E₀ := by
  let A := (mapExtendCanonicalIso (F U) (sheafK g) E₀)
  let B := (mapExtendCanonicalIso (F U) (sheafK f) E₀)
  let T := shiftFunctor (CochainComplex R ℤ) (-4 : ℤ)
  let e := ((FZ U).commShiftIso (-4 : ℤ)).app ((sheafK g).extend E₀)
  let M := m P f q g h γ hγ
  let G := openActionShifted P f q g h γ hγ U
  have hM := map_shiftedMap (F U) (actionSheafComponent P f q g h γ) (actualSheafComponent_d P f q g h γ hγ)
  have hd (n : ℕ) := actionSheafComponent_toSheafify P f q g h γ U n
  have hnd (n : ℕ) : (F U).map (actionSheafComponent P f q g h γ n) ≫
      ((FN U).obj (sheafK f)).d (4+n) (4+(n+1)) =
      ((FN U).obj (sheafK g)).d n (n+1) ≫ (F U).map (actionSheafComponent P f q g h γ (n+1)) := by
    have t := congrArg (fun z => (F U).map z) (actualSheafComponent_d P f q g h γ hγ n)
    rw [Functor.map_comp, Functor.map_comp] at t
    exact t
  have hN := shiftedMap_naturality (bettiSectionMap g U) (bettiSectionMap f U)
    (actionDegree P f q g h γ U) (fun n => (F U).map (actionSheafComponent P f q g h γ n))
    (actionDegree_d P f q g h γ hγ U) hnd hd
  let N := shiftedMap ((FN U).obj (sheafK g)) ((FN U).obj (sheafK f))
    (fun n => (F U).map (actionSheafComponent P f q g h γ n)) hnd
  have hM' : (FZ U).map M ≫ B.hom = e.hom ≫ T.map A.hom ≫ N := hM
  change T.map (extendMap (bettiSectionMap g U) E₀) ≫ T.map A.inv ≫ e.inv ≫ (FZ U).map M ≫ B.hom = _
  rw [hM']
  simp only [Category.assoc, e.inv_hom_id_assoc]
  let B' := T.mapIso A
  change _ ≫ B'.inv ≫ B'.hom ≫ N = _
  rw [B'.inv_hom_id_assoc]
  exact hN

#print axioms actionPlus_hom_eq
#print axioms openActionShifted_square

end

end MumfordUpstream.CurveSurfaceOpenCochainSquare
