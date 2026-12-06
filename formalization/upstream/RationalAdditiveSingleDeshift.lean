import MumfordUpstream.AdditiveRationalAbsoluteHomeomorphism
import MumfordUpstream.AdditiveSingleShiftTransport
import MumfordUpstream.DerivedGlobalScalarShift

/-! The shifted rational constant line can be read before or after
passing to its underlying additive constant line. -/

namespace MumfordUpstream.RationalAdditiveSingleDeshift

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves Mumford.CurveDerivedPushforward
open MumfordUpstream.RationalAdditivePushforwardGlobal MumfordUpstream.RationalClosedShiftComparisons
open MumfordUpstream.AdditiveRationalAbsoluteHomeomorphism MumfordUpstream.AdditiveSingleShiftTransport
open MumfordUpstream.RationalDerivedGlobalScalarDeck MumfordUpstream.DerivedGlobalScalarShift
open MumfordUpstream.AmbientBettiComparison MumfordUpstream.DerivedCompositeShift
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000
set_option maxRecDepth 3072

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Qm := ModuleCat.{0} ℚ
private abbrev UQ : Qm ⥤ Ab := forget₂ _ _
private abbrev R := RationalSheaves
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev F := rationalSheafForget
private abbrev J := rationalGlobalSections
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
local instance ratNormalQDerived (X : TopCat.{0}) : HasDerivedCategory (R X) := HasDerivedCategory.standard _
local instance ratNormalADerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance ratNormalAbDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance ratNormalModDerived : HasDerivedCategory Qm := HasDerivedCategory.standard _
local instance ratNormalGammaAdd (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
local instance ratNormalJAdd (X : TopCat.{0}) : (J X).Additive := by
  let S := (sheafSections (Opens.grothendieckTopology X) Qm).obj (Opposite.op (⊤ : Opens X))
  let : S.Additive := ⟨by intros; rfl⟩
  exact Functor.additive_of_iso (rationalGlobalSections_topIso X).symm
local instance (priority := 2000) ratNormalStandardDerivedShift {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
    (M : C ⥤ D) [M.Additive] : M.rightDerivedFunctorPlus.CommShift ℤ :=
  standardRightDerivedCommShift M

private abbrev Fd (X : TopCat.{0}) := (F X).rightDerivedFunctorPlus
private abbrev G (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlus
private abbrev Jd (X : TopCat.{0}) := derivedRationalGlobalSections X
private abbrev η (X : TopCat.{0}) := (forgetDerivedGammaIso X).symm
local instance ratNormalJdShift (X : TopCat.{0}) : (Jd X).CommShift ℤ :=
  standardRightDerivedCommShift (J X)
local instance ratNormalJdForgetShift (X : TopCat.{0}) :
    (derivedRationalGlobalSections X ⋙ (forget₂ Qm Ab).rightDerivedFunctorPlus).CommShift ℤ := by
  letI : ((forget₂ Qm Ab).rightDerivedFunctorPlus).CommShift ℤ := standardRightDerivedCommShift (forget₂ Qm Ab)
  infer_instance
private abbrev HA := DerivedCategory.Plus.homologyFunctor Ab
private abbrev HQ := DerivedCategory.Plus.homologyFunctor Qm
private abbrev B (X : TopCat.{0}) (n : ℤ) := G X ⋙ HA n
private abbrev q (X : TopCat.{0}) := (F X).obj (constantRationalSheaf X)
private abbrev c := constantRationalComplex
private abbrev q₂ (X : TopCat.{0}) := (DerivedCategory.Plus.singleFunctor (R X) 2).obj (constantRationalSheaf X)
private abbrev a₂ (X : TopCat.{0}) := (DerivedCategory.Plus.singleFunctor (A X) 2).obj (q X)
private abbrev a₀ (X : TopCat.{0}) := (DerivedCategory.Plus.singleFunctor (A X) 0).obj (q X)
private abbrev shiftA (X : TopCat.{0}) := shiftFunctor (DerivedCategory.Plus (A X)) (-2 : ℤ)
private abbrev shiftH := shiftFunctor (DerivedCategory.Plus Ab) (-2 : ℤ)
private abbrev tA := ((HA 0).shiftIso (-2 : ℤ) 6 4 (by decide)).hom
private abbrev tQ := ((HQ 0).shiftIso (-2 : ℤ) 6 4 (by decide)).hom

private def shQ (X : TopCat.{0}) : q₂ X ≅ (c X)⟦(-2 : ℤ)⟧ :=
  (((DerivedCategory.Plus.singleFunctors (R X)).shiftIso (-2 : ℤ) 2 0 (by decide)).app
    (constantRationalSheaf X)).symm
private def shA (X : TopCat.{0}) : a₂ X ≅ (a₀ X)⟦(-2 : ℤ)⟧ :=
  (((DerivedCategory.Plus.singleFunctors (A X)).shiftIso (-2 : ℤ) 2 0 (by decide)).app (q X)).symm

/-- Forgetting rational scalars on a degree-two constant line through
the shift of the degree-zero comparison. -/
def rationalAdditiveSingleTwoIso (X : TopCat.{0}) : (Fd X).obj (q₂ X) ≅ a₂ X :=
  (Fd X).mapIso (shQ X) ≪≫ ((Fd X).commShiftIso (-2 : ℤ)).app (c X) ≪≫
    (shiftA X).mapIso (rationalConstantToAdditiveSingle X) ≪≫ (shA X).symm

private def additiveDeshiftAtConstant (X : TopCat.{0}) :
    (B X 6).obj ((Fd X).obj ((c X)⟦(-2 : ℤ)⟧)) ⟶ (B X 4).obj ((Fd X).obj (c X)) :=
  (HA 6).map ((G X).map (((Fd X).commShiftIso (-2 : ℤ)).hom.app (c X))) ≫
    (HA 6).map (((G X).commShiftIso (-2 : ℤ)).hom.app ((Fd X).obj (c X))) ≫
    tA.app ((G X).obj ((Fd X).obj (c X)))

private def rationalDeshiftAtConstant (X : TopCat.{0}) :
    (rationalHypercohomology X 6).obj ((c X)⟦(-2 : ℤ)⟧) ⟶
      (rationalHypercohomology X 4).obj (c X) :=
  (HQ 6).map (((Jd X).commShiftIso (-2 : ℤ)).hom.app (c X)) ≫ tQ.app ((Jd X).obj (c X))

private theorem singleTwoDeshift (X : TopCat.{0}) :
    (B X 6).map (rationalAdditiveSingleTwoIso X).hom ≫ (additiveSingleDeshift X (q X) 2 4).hom ≫
      (B X 4).map (rationalConstantToAdditiveSingle X).inv =
    (B X 6).map ((Fd X).map (shQ X).hom) ≫ additiveDeshiftAtConstant X := by
  let K := c X
  let e := rationalConstantToAdditiveSingle X
  let d := shQ X
  let s := shA X
  let γ := G X
  let h := HA 6
  let C := ((Fd X).commShiftIso (-2 : ℤ)).hom.app K
  let ζ := ((γ.commShiftIso (-2 : ℤ)).hom)
  let f := (Fd X).map d.hom
  have hA : γ.map (f ≫ C ≫ (shiftA X).map e.hom ≫ s.inv) ≫ (γ.map s.hom ≫ ζ.app (a₀ X)) =
      γ.map f ≫ γ.map C ≫ ζ.app ((Fd X).obj K) ≫ shiftH.map (γ.map e.hom) := by
    have h := ζ.naturality e.hom
    simp only [γ.map_comp,Category.assoc,s.inv_hom_id_map_assoc]
    exact congrArg (fun u => γ.map f ≫ γ.map C ≫ u) h
  have ht : h.map (shiftH.map (γ.map e.hom)) ≫ tA.app (γ.obj (a₀ X)) =
      tA.app (γ.obj ((Fd X).obj K)) ≫ (HA 4).map (γ.map e.hom) := tA.naturality _
  change h.map (γ.map (f ≫ C ≫ (shiftA X).map e.hom ≫ s.inv)) ≫
      h.map (γ.map s.hom ≫ ζ.app (a₀ X)) ≫ tA.app (γ.obj (a₀ X)) ≫ (HA 4).map (γ.map e.inv) =
    h.map (γ.map f) ≫ h.map (γ.map C) ≫ h.map (ζ.app ((Fd X).obj K)) ≫ tA.app (γ.obj ((Fd X).obj K))
  rw [← h.map_comp_assoc,hA]
  simp only [h.map_comp,Category.assoc]
  rw [reassoc_of% ht,← (HA 4).map_comp,← γ.map_comp,e.hom_inv_id,γ.map_id,(HA 4).map_id]
  exact congrArg (h.map (γ.map f) ≫ h.map (γ.map C) ≫ h.map (ζ.app ((Fd X).obj K)) ≫ ·)
    (Category.comp_id (tA.app (γ.obj ((Fd X).obj K))))

private theorem deshiftAtConstant_scalar (X : TopCat.{0}) :
    additiveDeshiftAtConstant X ≫ (rationalAdditiveGlobalCohomology X 4 (c X)).hom =
    (rationalAdditiveGlobalCohomology X 6 ((c X)⟦(-2 : ℤ)⟧)).hom ≫ UQ.map (rationalDeshiftAtConstant X) := by
  let : ((forget₂ Qm Ab).rightDerivedFunctorPlus).CommShift ℤ := standardRightDerivedCommShift (forget₂ Qm Ab)
  let : (Jd X ⋙ UQ.rightDerivedFunctorPlus).CommShift ℤ := ratNormalJdForgetShift X
  let : NatTrans.CommShift (η X).symm.hom ℤ := forgetDerivedGammaIso_commShift X
  let : NatTrans.CommShift (η X).hom ℤ := NatTrans.CommShift.of_iso_inv (η X).symm ℤ
  have h := scalarGlobalCohomologyIso_shiftTwo (F X) (J X) (Γ X) UQ (η X) 6 4 (by decide) (c X)
  change _ ≫ _ ≫ _ ≫ (rationalAdditiveGlobalCohomology X 4 (c X)).hom =
    (rationalAdditiveGlobalCohomology X 6 ((c X)⟦(-2 : ℤ)⟧)).hom ≫ UQ.map (rationalDeshiftAtConstant X) at h
  unfold additiveDeshiftAtConstant
  simp only [Category.assoc]
  exact h

/-- The rational abelian-group readout of the normal degree agrees with
ordinary rational cohomology on the divisor. -/
theorem rationalAdditiveSingleDeshift (X : TopCat.{0}) :
    (B X 6).map (rationalAdditiveSingleTwoIso X).hom ≫
      (additiveSingleDeshift X (q X) 2 4).hom ≫
      (B X 4).map (rationalConstantToAdditiveSingle X).inv ≫
      (rationalAdditiveGlobalCohomology X 4 (c X)).hom =
    (rationalAdditiveGlobalCohomology X 6 (q₂ X)).hom ≫
      UQ.map ((rationalHypercohomology X 6).map (shQ X).hom ≫ rationalDeshiftAtConstant X) := by
  let η := (rationalDerivedGlobalScalarIso X).symm
  have hn : (B X 6).map ((Fd X).map (shQ X).hom) ≫
        (rationalAdditiveGlobalCohomology X 6 ((c X)⟦(-2 : ℤ)⟧)).hom =
      (rationalAdditiveGlobalCohomology X 6 (q₂ X)).hom ≫
        UQ.map ((rationalHypercohomology X 6).map (shQ X).hom) :=
    scalarGlobalCohomologyIso_naturality
      (F X) (J X) (Γ X) UQ η 6 (shQ X).hom
  calc
    _ = ((B X 6).map ((Fd X).map (shQ X).hom) ≫ additiveDeshiftAtConstant X) ≫
        (rationalAdditiveGlobalCohomology X 4 (c X)).hom := by
      simp only [Category.assoc]
      exact congrArg (· ≫ (rationalAdditiveGlobalCohomology X 4 (c X)).hom) (singleTwoDeshift X) |>.trans
        (Category.assoc _ _ _)
    _ = _ := by
      rw [Category.assoc,deshiftAtConstant_scalar,← Category.assoc,hn,Category.assoc,← UQ.map_comp]

#print axioms rationalAdditiveSingleDeshift

end
end MumfordUpstream.RationalAdditiveSingleDeshift
