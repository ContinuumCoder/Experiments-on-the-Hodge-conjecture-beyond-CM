import MumfordUpstream.LerayFiberRestriction
import MumfordUpstream.RationalOpenGlobalRectangle

/-! The fixed injective model used in the fiber germ comparison computes
the actual derived whole-space restriction, with its specified units. -/

namespace Mumford.LerayFiberRestriction

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveDerivedStalk
open Mumford.CurveDerivedGlobalGerm Mumford.CurveFiberStalk
open MumfordUpstream.RationalOpenGlobalRectangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

private abbrev Coeff := ModuleCat.{0} ℚ
private abbrev Sh (X : TopCat.{0}) := RationalSheaves X
private abbrev Γ := rationalGlobalSections
private abbrev ΓD := derivedRationalGlobalSections

local instance (X : TopCat.{0}) : HasDerivedCategory (Sh X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Coeff := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (Γ X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Coeff).isRightAdjoint
local instance (X : TopCat.{0}) : (Γ X).Additive := Functor.additive_of_preserves_binary_products _
local instance {X Y : TopCat.{0}} (f : X ⟶ Y) : (rationalSheafPushforward f).Additive where
  map_add := by intros; rfl

private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := rationalSheafPushforward f
private abbrev R {X Y : TopCat.{0}} (f : X ⟶ Y) := derivedRationalPushforward f
private abbrev C (X : TopCat.{0}) := CochainComplex.Plus (Sh X)
private abbrev Qm := DerivedCategory.Plus.Q (C := Coeff)
private abbrev Qs (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := Sh X)
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor Coeff n

variable {X Y : TopCat.{0}} (f : X ⟶ Y)

private abbrev J (M : ConstantInjectiveModel X) :=
  (InjectiveObject.ι (Sh X)).mapCochainComplexPlus.obj M.terms

private abbrev E (X : TopCat.{0}) :=
  (sheafSections (Opens.grothendieckTopology X) Coeff).obj (op ⊤)

local instance (X : TopCat.{0}) :
    ((sheafSections (Opens.grothendieckTopology X) Coeff).obj (op ⊤)).Additive where
  map_add := rfl

private abbrev topModel {X : TopCat.{0}} (K : C X) :
    ((Γ X).mapHomologicalComplex (.up ℤ)).obj K.obj ≅
      ((E X).mapHomologicalComplex (.up ℤ)).obj K.obj := by
  let F := E X
  letI : F.Additive := ⟨by intros; rfl⟩
  let e : Γ X ≅ F := rationalGlobalSections_topIso X
  exact (NatIso.mapHomologicalComplex e (.up ℤ)).app K.obj

private abbrev cochainSectionsIso :=
  mapCochainComplexPlusCompNatIso (P f) (Γ Y) (rationalGlobalSections_pushforwardIso f)

private theorem cochainSections_top (K : C X) :
    ((cochainSectionsIso f).hom.app K).hom ≫ (topModel K).hom =
      (topModel ((P f).mapCochainComplexPlus.obj K)).hom := by
  apply HomologicalComplex.Hom.ext
  funext n
  change ((cochainSectionsIso f).hom.app K).hom.f n ≫
    (rationalGlobalSections_topIso X).hom.app (K.obj.X n) =
      (rationalGlobalSections_topIso Y).hom.app ((P f).obj (K.obj.X n))
  rw [mapCochainComplexPlusCompNatIso_hom_f]
  let a := (rationalGlobalSections_topIso Y).hom.app ((P f).obj (K.obj.X n))
  let b := (rationalGlobalSections_topIso X).app (K.obj.X n)
  change (a ≫ 𝟙 _ ≫ b.inv) ≫ b.hom = a
  simp only [Category.assoc, Category.id_comp, Iso.inv_hom_id, Category.comp_id]

private theorem cochainGlobalHomology_pushforward (M : ConstantInjectiveModel X) (n : ℤ) :
    homologyMap ((cochainSectionsIso f).hom.app (J M)).hom n ≫
      (homologyMapIso (topModel (J M)) n).hom ≫ (sectionModelCohomologyIso f M ⊤ n).hom =
    (cochainGlobalHomologyIso (pushedComplex f M) n).hom := by
  let l := ((cochainSectionsIso f).hom.app (J M)).hom
  let p := (topModel (J M)).hom
  let q := (topModel (pushedComplex f M)).hom
  let a := (sectionModelCohomologyIso f M ⊤ n).hom
  change homologyMap l n ≫ homologyMap p n ≫ a = homologyMap q n ≫ a
  rw [← Category.assoc, ← homologyMap_comp, cochainSections_top]

private def sourceSectionUnit (M : ConstantInjectiveModel X) :
    Qm.obj ((Γ X).mapCochainComplexPlus.obj (J M)) ≅ (ΓD X).obj (constantRationalComplex X) := by
  have (j : ℤ) : Injective ((J M).obj.X j) := (M.terms.obj.X j).property
  let u := (Γ X).rightDerivedFunctorPlusUnit.app (J M)
  let h : IsIso u := isIso_rightDerivedUnit_of_injective (Γ X) (J M)
  exact (@asIso _ _ _ _ u h) ≪≫ (ΓD X).mapIso M.resolve

private def targetSectionUnit (M : ConstantInjectiveModel X) :
    Qm.obj ((Γ Y).mapCochainComplexPlus.obj (pushedComplex f M)) ≅
      (ΓD Y).obj (directImageConstant f) := by
  let : (P f).PreservesInjectiveObjects := rationalPushforward_preservesInjectives f
  have (j : ℤ) : Injective ((pushedComplex f M).obj.X j) := by
    let : Injective ((J M).obj.X j) := (M.terms.obj.X j).property
    change Injective ((P f).obj ((J M).obj.X j))
    infer_instance
  let u := (Γ Y).rightDerivedFunctorPlusUnit.app (pushedComplex f M)
  let h : IsIso u := isIso_rightDerivedUnit_of_injective (Γ Y) (pushedComplex f M)
  exact (@asIso _ _ _ _ u h) ≪≫ (ΓD Y).mapIso (pushedComplexIso f M)

private theorem sectionUnit_pushforward (M : ConstantInjectiveModel X) :
    (targetSectionUnit f M).hom ≫ (derivedSections_pushforwardIso f).hom.app (constantRationalComplex X) =
      Qm.map ((cochainSectionsIso f).hom.app (J M)) ≫ (sourceSectionUnit M).hom := by
  let T := derivedSections_pushforwardIso f
  let P₀ := pushedComplex f M
  let a : Qm.obj ((Γ Y).mapCochainComplexPlus.obj P₀) ⟶ (ΓD Y).obj ((Qs Y).obj P₀) :=
    (Γ Y).rightDerivedFunctorPlusUnit.app P₀
  let b := (P f).rightDerivedFunctorPlusUnit.app (J M)
  let c := M.resolve.hom
  let d := (Γ X).rightDerivedFunctorPlusUnit.app (J M)
  let e := (cochainSectionsIso f).hom.app (J M)
  have hT : (ΓD Y).map ((R f).map c) ≫ T.hom.app (constantRationalComplex X) =
      T.hom.app ((Qs X).obj (J M)) ≫ (ΓD X).map c := T.hom.naturality c
  have hU : a ≫ (ΓD Y).map b ≫ T.hom.app ((Qs X).obj (J M)) = Qm.map e ≫ d :=
    derivedSections_pushforwardIso_unit f (J M)
  change (a ≫ (ΓD Y).map (b ≫ (R f).map c)) ≫ T.hom.app (constantRationalComplex X) =
    Qm.map e ≫ d ≫ (ΓD X).map c
  simp only [Functor.map_comp, Category.assoc, hT]
  calc
    _ = (a ≫ (ΓD Y).map b ≫ T.hom.app ((Qs X).obj (J M))) ≫ (ΓD X).map c := by
      simp only [Category.assoc]
    _ = _ := (congrArg (· ≫ (ΓD X).map c) hU).trans (Category.assoc _ _ _)

private theorem globalSections_pushforward_homology (M : ConstantInjectiveModel X) (n : ℤ) :
    (hypercohomology_pushforwardIso f n (constantRationalComplex X)).hom ≫
      (totalCohomologyModelIso f M n).hom =
    (H n).map (targetSectionUnit f M).inv ≫
      (DerivedCategory.homologyFunctorFactors Coeff n).hom.app
        ((Γ Y).mapCochainComplexPlus.obj (pushedComplex f M)).obj ≫
      (cochainGlobalHomologyIso (pushedComplex f M) n).hom := by
  let e := targetSectionUnit f M
  let d := sourceSectionUnit M
  let T : (ΓD Y).obj (directImageConstant f) ⟶ (ΓD X).obj (constantRationalComplex X) :=
    (derivedSections_pushforwardIso f).hom.app (constantRationalComplex X)
  let a := (cochainSectionsIso f).hom.app (J M)
  let b := (DerivedCategory.homologyFunctorFactors Coeff n).hom
  let c := (homologyMapIso (topModel (J M)) n).hom
  let p := (sectionModelCohomologyIso f M ⊤ n).hom
  let h := (cochainGlobalHomologyIso (pushedComplex f M) n).hom
  have hu : T ≫ d.inv = e.inv ≫ Qm.map a := by
    apply (cancel_epi e.hom).mp
    rw [← Category.assoc, sectionUnit_pushforward, Category.assoc, d.hom_inv_id,
      Category.comp_id, e.hom_inv_id_assoc]
  have hb : (H n).map (Qm.map a) ≫ b.app ((Γ X).mapCochainComplexPlus.obj (J M)).obj =
      b.app ((Γ Y).mapCochainComplexPlus.obj (pushedComplex f M)).obj ≫ homologyMap a.hom n :=
    b.naturality a.hom
  have hc : homologyMap a.hom n ≫ c ≫ p = h := cochainGlobalHomology_pushforward f M n
  change (H n).map T ≫ (H n).map d.inv ≫ b.app _ ≫ c ≫ p =
    (H n).map e.inv ≫ b.app _ ≫ h
  rw [← (H n).map_comp_assoc, hu, (H n).map_comp_assoc]
  calc
    _ = (H n).map e.inv ≫ ((H n).map (Qm.map a) ≫ b.app _) ≫ c ≫ p := by
      simp only [Category.assoc]
    _ = (H n).map e.inv ≫ b.app _ ≫ (homologyMap a.hom n ≫ c ≫ p) := by
      exact congrArg (fun m => (H n).map e.inv ≫ m ≫ c ≫ p) hb |>.trans
        (by simp only [Category.assoc] <;> rfl)
    _ = _ := congrArg (fun m => (H n).map e.inv ≫ b.app _ ≫ m) hc

/-- The actual first-step Betti map factors through the canonical derived
global-sections comparison. Its construction through a stalk introduces
no additional automorphism of the ordinary cohomology of the regular open. -/
theorem firstStepToBetti_eq_canonical {X Y : TopCat.{0}} (f : X ⟶ Y)
    (I : InjectiveResolution (constantRationalSheaf X)) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X] (n : ℕ) (s : Y) :
    firstStepToBetti f I n s =
      (rationalHypercohomology Y (n : ℤ)).map
        (((DerivedCategory.Plus.TStructure.t (C := Sh Y)).truncLTι (n : ℤ)).app (directImageConstant f)) ≫
      (hypercohomology_pushforwardIso f (n : ℤ) (constantRationalComplex X)).hom ≫
      (totalBettiSheafIso f I n).inv := by
  let M := ofInjectiveResolution X I
  let h := (H (n : ℤ)).map (targetSectionUnit f M).inv ≫
    (DerivedCategory.homologyFunctorFactors Coeff (n : ℤ)).hom.app
      ((Γ Y).mapCochainComplexPlus.obj (pushedComplex f M)).obj ≫
    (cochainGlobalHomologyIso (pushedComplex f M) (n : ℤ)).hom
  let a := (hypercohomology_pushforwardIso f (n : ℤ) (constantRationalComplex X)).hom
  let b := totalCohomologyModelIso f M (n : ℤ)
  have he : a ≫ b.hom = h := globalSections_pushforward_homology f M (n : ℤ)
  let d := (rationalHypercohomology Y (n : ℤ)).map
    (((DerivedCategory.Plus.TStructure.t (C := Sh Y)).truncLTι (n : ℤ)).app (directImageConstant f))
  let v := (totalBettiSheafIso f I n).inv
  change d ≫ (h ≫ b.inv ≫ v) = d ≫ a ≫ v
  rw [← he, Category.assoc a, b.hom_inv_id_assoc]

#print axioms firstStepToBetti_eq_canonical

end
end Mumford.LerayFiberRestriction
