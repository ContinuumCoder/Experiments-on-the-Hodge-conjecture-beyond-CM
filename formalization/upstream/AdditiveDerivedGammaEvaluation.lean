import MumfordUpstream.AdditiveOpenGlobalRectangle
import MumfordUpstream.ComplexSheafPushforwardComparison
import MumfordUpstream.DerivedNatIsoShift
import MumfordUpstream.LastTermHypercohomologyPushforward

/-! Derived global sections defined by the sheaf limit and those defined
by evaluation at the terminal open agree under direct image. -/

namespace MumfordUpstream.AdditiveDerivedGammaEvaluation

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.AdditiveOpenGlobalRectangle MumfordUpstream.ComplexSheafPushforwardComparison
open MumfordUpstream.DerivedPushforwardCoefficient MumfordUpstream.DerivedNatIsoShift
open MumfordUpstream.ZariskiLowDegreeLeray
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev Γ (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) Ab
private abbrev E (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward Ab f
local instance gammaEvalDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance gammaEvalCoeffDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance gammaEvalSectionsAdditive (X : TopCat.{0}) : (Γ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Ab).right_adjoint_additive
local instance gammaEvalTopAdditive (X : TopCat.{0}) : (E X).Additive := ⟨by intros; rfl⟩
local instance gammaEvalPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive := ⟨by intros; rfl⟩
local instance gammaEvalPushInjective {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).PreservesInjectiveObjects :=
  sheafPushforward_preservesInjectiveObjects f

private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev QA := DerivedCategory.Plus.Q (C := Ab)
private abbrev G (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlus
private abbrev F (X : TopCat.{0}) := (E X).rightDerivedFunctorPlus
private abbrev R {X Y : TopCat.{0}} (f : X ⟶ Y) := (P f).rightDerivedFunctorPlus

private abbrev e (X : TopCat.{0}) : Γ X ≅ E X :=
  Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X) Ab isTerminalTop

def derivedGammaEvaluationIso (X : TopCat.{0}) := rightDerivedNatIso (e X)

theorem derivedGammaEvaluation_pushforward {X Y : TopCat.{0}} (f : X ⟶ Y)
    (L : DerivedCategory.Plus (A X)) :
    (derivedPushSectionsIso (P f) (Γ Y) (Γ X) (additivePushforwardSectionsIso f)).hom.app L ≫
      (derivedGammaEvaluationIso X).hom.app L =
    (derivedGammaEvaluationIso Y).hom.app ((R f).obj L) ≫ (additiveDerivedSections_pushforwardIso f).hom.app L := by
  let I := (InjectiveObject.ι (A X)).mapCochainComplexPlus
  have : (I ⋙ Q X).EssSurj :=
    (CochainComplex.Plus.localizerMorphism (A X)).essSurj_of_hasRightResolutions (Q X)
  let K' := (I ⋙ Q X).objPreimage L
  let K := I.obj K'
  let a := (additivePushforwardSectionsIso f)
  let θ := (derivedPushSectionsIso (P f) (Γ Y) (Γ X) a).hom
  let θ' := (additiveDerivedSections_pushforwardIso f).hom
  let s := (derivedGammaEvaluationIso X).hom
  let t := (derivedGammaEvaluationIso Y).hom
  let v := (I ⋙ Q X).objObjPreimageIso L
  let M := (Q X).obj K
  let C := (P f).mapCochainComplexPlus.obj K
  let p := (P f).rightDerivedFunctorPlusUnit.app K
  let u := (Γ Y).rightDerivedFunctorPlusUnit.app C ≫ (G Y).map p
  let F₀ := R f ⋙ G Y
  let LHS : F₀ ⟶ F X := θ ≫ s
  let RHS : F₀ ⟶ F X := Functor.whiskerLeft (R f) t ≫ θ'
  have hi (n : ℤ) : Injective (K.obj.X n) := (K'.obj.X n).property
  have hi' (n : ℤ) : Injective (C.obj.X n) := by
    change Injective ((P f).obj (K.obj.X n))
    infer_instance
  let : IsIso p := isIso_rightDerivedUnit_of_injective (P f) K
  let : IsIso ((Γ Y).rightDerivedFunctorPlusUnit.app C) := isIso_rightDerivedUnit_of_injective (Γ Y) C
  let : Epi u := by dsimp only [u]; infer_instance
  have h₀ : u ≫ θ.app M =
      QA.map ((mapCochainComplexPlusCompNatIso (P f) (Γ Y) a).hom.app K) ≫
        (Γ X).rightDerivedFunctorPlusUnit.app K :=
    (Category.assoc _ _ _).trans (derivedPushSectionsIso_unit (P f) (Γ Y) (Γ X) a K)
  have huY : (Γ Y).rightDerivedFunctorPlusUnit.app C ≫ t.app ((Q Y).obj C) =
      QA.map ((boundedCochainNatIso (e Y)).hom.app C) ≫ (E Y).rightDerivedFunctorPlusUnit.app C :=
    rightDerivedNatIso_unit (e Y) C
  have huX : (Γ X).rightDerivedFunctorPlusUnit.app K ≫ s.app M =
      QA.map ((boundedCochainNatIso (e X)).hom.app K) ≫ (E X).rightDerivedFunctorPlusUnit.app K :=
    rightDerivedNatIso_unit (e X) K
  have h₁ : u ≫ t.app ((R f).obj M) ≫ θ'.app M =
      QA.map ((boundedCochainNatIso (e Y)).hom.app C) ≫ (E X).rightDerivedFunctorPlusUnit.app K := by
    have hn := t.naturality p
    change (G Y).map p ≫ t.app ((R f).obj M) =
      t.app ((Q Y).obj C) ≫ (F Y).map p at hn
    dsimp only [u]
    rw [Category.assoc,reassoc_of% hn,reassoc_of% huY]
    have hh₀ : (E Y).rightDerivedFunctorPlusUnit.app C ≫ (F Y).map p ≫ θ'.app M =
        (E X).rightDerivedFunctorPlusUnit.app K := by
      let w := (rightDerivedCompositionIsoOfPreservesInjectives (P f) (E Y)).app M
      change _ ≫ _ ≫ w.inv = _
      have hh := rightDerivedCompositionOfPreservesInjectives_unit_app (P f) (E Y) K
      change (E X).rightDerivedFunctorPlusUnit.app K ≫ w.hom =
        (E Y).rightDerivedFunctorPlusUnit.app C ≫ (F Y).map p at hh
      rw [← Category.assoc,← hh,Category.assoc,w.hom_inv_id]
      exact Category.comp_id _
    rw [hh₀]
  have hC : (mapCochainComplexPlusCompNatIso (P f) (Γ Y) a).hom.app K ≫
        (boundedCochainNatIso (e X)).hom.app K =
      (boundedCochainNatIso (e Y)).hom.app C := by
    apply (CochainComplex.Plus.ι Ab).map_injective
    apply HomologicalComplex.Hom.ext
    funext n
    change ((mapCochainComplexPlusCompNatIso (P f) (Γ Y) a).hom.app K).hom.f n ≫
        ((boundedCochainNatIso (e X)).hom.app K).hom.f n =
      ((boundedCochainNatIso (e Y)).hom.app C).hom.f n
    simp only [mapCochainComplexPlusCompNatIso_hom_f,boundedCochainNatIso_hom_f]
    simp only [a,additivePushforwardSectionsIso,Iso.trans_hom,Iso.symm_hom,Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app,NatTrans.comp_app,Iso.refl_hom,Category.id_comp,Category.assoc,
      Iso.inv_hom_id_app_assoc]
    change (e Y).hom.app ((P f).obj (K.obj.X n)) ≫
        (e X).inv.app (K.obj.X n) ≫ (e X).hom.app (K.obj.X n) =
      (e Y).hom.app ((P f).obj (K.obj.X n))
    rw [Iso.inv_hom_id_app]
    exact Category.comp_id _
  have hM : LHS.app M = RHS.app M := by
    apply (cancel_epi u).mp
    change u ≫ θ.app M ≫ s.app M = u ≫ t.app ((R f).obj M) ≫ θ'.app M
    rw [reassoc_of% h₀,huX,← QA.map_comp_assoc,hC,h₁]
  have hL : LHS.app L = RHS.app L := (cancel_epi (F₀.mapIso v).hom).mp
    ((LHS.naturality v.hom).trans ((congrArg (· ≫ (F X).map v.hom) hM).trans (RHS.naturality v.hom).symm))
  exact hL

#print axioms derivedGammaEvaluation_pushforward

end
end MumfordUpstream.AdditiveDerivedGammaEvaluation
