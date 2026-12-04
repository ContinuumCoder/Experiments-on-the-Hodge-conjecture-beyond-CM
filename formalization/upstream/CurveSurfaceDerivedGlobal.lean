import MumfordUpstream.CurveSurfaceGlobalCochainSquare
import MumfordUpstream.DerivedShiftedSectionSquare

/-! # The native higher-direct-image action on ordinary Betti cochains -/

namespace MumfordUpstream.CurveSurfaceDerivedGlobal

open CategoryTheory Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open MumfordUpstream.CurveBettiGlobalComparison MumfordUpstream.CurveBettiCochainModel
open MumfordUpstream.CurveSurfaceGlobalCochainSquare MumfordUpstream.CurveFamilyDerivedAction
open MumfordUpstream.FiniteCoverCochainTrace MumfordUpstream.DerivedShiftedSectionSquare
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev K := Basic.singularCochains Q
private abbrev eNat := ComplexShape.embeddingUpNat
private abbrev k := (-4 : ℤ)

local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory R := HasDerivedCategory.standard _
local instance (S : TopCat.{0}) : (rationalGlobalSections S).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology S) R).isRightAdjoint
local instance (S : TopCat.{0}) : (rationalGlobalSections S).Additive :=
  Functor.additive_of_preserves_binary_products _
local instance (S : TopCat.{0}) : (derivedRationalGlobalSections S).CommShift ℤ := by
  change (rationalGlobalSections S).rightDerivedFunctorPlus.CommShift ℤ
  infer_instance

private abbrev Γ (S : TopCat.{0}) := rationalGlobalSections S
private abbrev ΓD (S : TopCat.{0}) := derivedRationalGlobalSections S
private abbrev QS (S : TopCat.{0}) := DerivedCategory.Plus.Q (C := RationalSheaves S)
private abbrev QM := DerivedCategory.Plus.Q (C := R)
private abbrev T := shiftFunctor (DerivedCategory.Plus R) k

variable {X S : TopCat.{0}} (f : X ⟶ S)

private abbrev totalPlus {A : TopCat.{0}} (x : A ⟶ S) : CochainComplex.Plus R :=
  ⟨(K (TopCat.of ((Opens.map x).obj (⊤ : Opens S)))).extend eNat, ⟨0, inferInstance⟩⟩

variable [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  (I : InjectiveResolution (constantRationalSheaf X))

/-- The actual Betti complex on the whole inverse image computes the
global cohomology of the native derived direct image. -/
def nativeBettiGlobalIso : QM.obj (totalPlus f) ≅ (ΓD S).obj (directImageConstant f) := by
  let : IsIso (bettiGlobalToDerived f) := bettiGlobalToDerived_isIso f I
  exact asIso (bettiGlobalToDerived f) ≪≫ (ΓD S).mapIso (bettiDerivedImageIso f I)

variable {E C : TopCat.{0}} {p : E ⟶ X} (P : FiniteCover p)
  (q : E ⟶ C) (g : C ⟶ S) (h : q ≫ g = p ≫ f)
  (γ : (K E).X 4) (hγ : (K E).d 4 5 γ = 0)
  [LocallyPathConnectedSpace C] [StronglyLocallyContractibleSpace C] [MetrizableSpace C]
  (J : InjectiveResolution (constantRationalSheaf C))

/-- Taking native derived sections of the actual family operation is
exactly the same pullback, cup and finite trace on the Betti cochain model. -/
theorem nativeSurfaceAction_global_square :
    T.map (nativeBettiGlobalIso g J).hom ≫ ((ΓD S).commShiftIso k).inv.app (directImageConstant g) ≫
      (ΓD S).map (actionDerived P f q g h γ hγ J I) =
    (QM.commShiftIso k).inv.app (totalPlus g) ≫ QM.map (surfaceGlobalPlus P f q g h γ hγ) ≫
      (nativeBettiGlobalIso f I).hom := by
  let D := ΓD S
  let m := actionPlus P f q g h γ hγ
  let Ug := bettiGlobalToDerived g
  let Uf := bettiGlobalToDerived f
  let eg := bettiDerivedImageIso g J
  let ef := bettiDerivedImageIso f I
  let cg := (D.commShiftIso k).app (bettiDerivedObject g)
  let cg' := (D.commShiftIso k).app (directImageConstant g)
  let s := ((QS S).commShiftIso k).app (bettiPlusComplex g)
  let T' := shiftFunctor (DerivedCategory.Plus (RationalSheaves S)) k
  have hn : T.map (D.map eg.hom) ≫ cg'.inv = cg.inv ≫ D.map (T'.map eg.hom) :=
    (D.commShiftIso k).inv.naturality eg.hom
  have hc := (D.mapIso (T'.mapIso eg)).hom_inv_id_assoc
    (D.map (s.inv ≫ (QS S).map m) ≫ D.map ef.hom)
  change T.map (Ug ≫ D.map eg.hom) ≫ cg'.inv ≫
      D.map ((T'.mapIso eg).inv ≫ s.inv ≫ (QS S).map m ≫ ef.hom) = _
  calc
    _ = T.map Ug ≫ cg.inv ≫ D.map (s.inv ≫ (QS S).map m) ≫ D.map ef.hom := by
      rw [T.map_comp, Category.assoc, ← Category.assoc (T.map (D.map eg.hom)), hn]
      simp only [Category.assoc, D.map_comp]
      simpa only [Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp, Category.assoc] using
        congrArg (fun z => T.map Ug ≫ cg.inv ≫ z) hc
    _ = _ := by
      have h₀ : T.map Ug ≫ cg.inv ≫ D.map (s.inv ≫ (QS S).map m) =
          (QM.commShiftIso k).inv.app (totalPlus g) ≫ QM.map (surfaceGlobalPlus P f q g h γ hγ) ≫ Uf :=
        lift_shifted_square (Γ S) k m (bettiGlobalSectionMap g) (bettiGlobalSectionMap f)
        (surfaceGlobalPlus P f q g h γ hγ) (globalActionCochainSquare P f q g h γ hγ)
      have hh := congrArg (· ≫ D.map ef.hom) h₀
      change _ = (QM.commShiftIso k).inv.app (totalPlus g) ≫ QM.map (surfaceGlobalPlus P f q g h γ hγ) ≫
        Uf ≫ D.map ef.hom
      simpa only [Category.assoc] using hh

#print axioms nativeBettiGlobalIso
#print axioms nativeSurfaceAction_global_square

end

end MumfordUpstream.CurveSurfaceDerivedGlobal
