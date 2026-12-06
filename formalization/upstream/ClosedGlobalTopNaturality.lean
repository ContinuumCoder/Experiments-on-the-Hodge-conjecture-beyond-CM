import MumfordUpstream.AdditiveOpenGlobalRectangle
import MumfordUpstream.DerivedNatIsoShift

/-! The terminal-open and sheaf global-section functors have the same
normalized comparison for direct image. -/

namespace MumfordUpstream.ClosedGlobalTopNaturality

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex TopologicalSpace
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.AdditiveOpenGlobalRectangle MumfordUpstream.DerivedNatIsoShift
open MumfordUpstream.DerivedPushforwardCoefficient MumfordUpstream.ZariskiLowDegreeLeray
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev Γ₀ (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) Ab
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev P {D X : TopCat.{0}} (f : D ⟶ X) := TopCat.Sheaf.pushforward Ab f

local instance closedTopSheafDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance closedTopAbDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance closedTopΓ₀Additive (X : TopCat.{0}) : (Γ₀ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Ab).right_adjoint_additive
local instance closedTopΓAdditive (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
local instance closedTopPAdditive {D X : TopCat.{0}} (f : D ⟶ X) : (P f).Additive := ⟨by intros; rfl⟩
local instance closedTopPInj {D X : TopCat.{0}} (f : D ⟶ X) : (P f).PreservesInjectiveObjects :=
  sheafPushforward_preservesInjectiveObjects f

private abbrev α (X : TopCat.{0}) : Γ₀ X ≅ Γ X :=
  Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X) Ab isTerminalTop
private abbrev G₀ (X : TopCat.{0}) := (Γ₀ X).rightDerivedFunctorPlus
private abbrev G (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlus
private abbrev R {D X : TopCat.{0}} (f : D ⟶ X) := (P f).rightDerivedFunctorPlus
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev QA := DerivedCategory.Plus.Q (C := Ab)

def derivedGlobalTopIso (X : TopCat.{0}) : G₀ X ≅ G X := rightDerivedNatIso (α X)

def derivedGlobalSectionsDirectImageIso {D X : TopCat.{0}} (f : D ⟶ X) :
    R f ⋙ G₀ X ≅ G₀ D :=
  derivedPushSectionsIso (P f) (Γ₀ X) (Γ₀ D) (sheafPushforwardGlobalSectionsIso f)

private theorem cochainTop {D X : TopCat.{0}} (f : D ⟶ X) (K : CochainComplex.Plus (A D)) :
    (boundedCochainNatIso (α X)).hom.app ((P f).mapCochainComplexPlus.obj K) =
    (mapCochainComplexPlusCompNatIso (P f) (Γ₀ X) (sheafPushforwardGlobalSectionsIso f)).hom.app K ≫
      (boundedCochainNatIso (α D)).hom.app K := by
  apply (CochainComplex.Plus.ι Ab).map_injective
  apply HomologicalComplex.Hom.ext
  funext n
  change ((boundedCochainNatIso (α X)).hom.app ((P f).mapCochainComplexPlus.obj K)).hom.f n =
    ((mapCochainComplexPlusCompNatIso (P f) (Γ₀ X) (sheafPushforwardGlobalSectionsIso f)).hom.app K).hom.f n ≫
      ((boundedCochainNatIso (α D)).hom.app K).hom.f n
  simp only [boundedCochainNatIso_hom_f,mapCochainComplexPlusCompNatIso_hom_f]
  let t := (α D).app (K.obj.X n)
  let u := (α X).hom.app ((P f).obj (K.obj.X n))
  change u = (u ≫ 𝟙 _ ≫ t.inv) ≫ t.hom
  simp only [Category.assoc,Category.id_comp,t.inv_hom_id,Category.comp_id]
  exact (Category.comp_id u).symm

private theorem atInjective {D X : TopCat.{0}} (f : D ⟶ X) (K : CochainComplex.Plus (A D))
    [∀ n, Injective (K.obj.X n)] :
    (derivedGlobalTopIso X).hom.app ((R f).obj ((Q D).obj K)) ≫
      (additiveDerivedSections_pushforwardIso f).hom.app ((Q D).obj K) =
    (derivedGlobalSectionsDirectImageIso f).hom.app ((Q D).obj K) ≫
      (derivedGlobalTopIso D).hom.app ((Q D).obj K) := by
  let L := (P f).mapCochainComplexPlus.obj K
  let b := (P f).rightDerivedFunctorPlusUnit.app K
  let t := (Q D).obj K
  let a := (Γ₀ X).rightDerivedFunctorPlusUnit.app L
  let a' := (Γ X).rightDerivedFunctorPlusUnit.app L
  let αX := (derivedGlobalTopIso X).hom
  let αD := (derivedGlobalTopIso D).hom.app t
  let θ := (derivedGlobalSectionsDirectImageIso f).hom.app t
  let θ' := (additiveDerivedSections_pushforwardIso f).hom.app t
  let q := (boundedCochainNatIso (α X)).hom.app L
  let r := (mapCochainComplexPlusCompNatIso (P f) (Γ₀ X) (sheafPushforwardGlobalSectionsIso f)).hom.app K
  let s := (boundedCochainNatIso (α D)).hom.app K
  let U := (Γ D).rightDerivedFunctorPlusUnit.app K
  let U₀ := (Γ₀ D).rightDerivedFunctorPlusUnit.app K
  have hn : (G₀ X).map b ≫ αX.app ((R f).obj t) = αX.app ((Q X).obj L) ≫ (G X).map b :=
    αX.naturality b
  have hq : a ≫ αX.app ((Q X).obj L) = QA.map q ≫ a' := rightDerivedNatIso_unit (α X) L
  have hr : a ≫ (G₀ X).map b ≫ θ = QA.map r ≫ U₀ :=
    derivedPushSectionsIso_unit (P f) (Γ₀ X) (Γ₀ D) (sheafPushforwardGlobalSectionsIso f) K
  have hs : U₀ ≫ αD = QA.map s ≫ U := rightDerivedNatIso_unit (α D) K
  have hy : a' ≫ (G X).map b ≫ θ' = U := by
    let e := (rightDerivedCompositionIsoOfPreservesInjectives (P f) (Γ X)).app t
    have h := rightDerivedCompositionOfPreservesInjectives_unit_app (P f) (Γ X) K
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.inv) h.symm)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (U ≫ ·) e.hom_inv_id).trans (Category.comp_id U)))
  have hL (n : ℤ) : Injective (L.obj.X n) := by
    change Injective ((P f).obj (K.obj.X n))
    infer_instance
  let : IsIso a := isIso_rightDerivedUnit_of_injective (Γ₀ X) L
  let : IsIso b := isIso_rightDerivedUnit_of_injective (P f) K
  let u := a ≫ (G₀ X).map b
  let : Epi u := by dsimp only [u]; infer_instance
  apply (cancel_epi u).mp
  change u ≫ αX.app ((R f).obj t) ≫ θ' = u ≫ θ ≫ αD
  calc
    _ = a ≫ (αX.app ((Q X).obj L) ≫ (G X).map b) ≫ θ' := by
      simpa only [u,Category.assoc] using congrArg (fun m => a ≫ m ≫ θ') hn
    _ = QA.map q ≫ U := by
      simp only [Category.assoc,reassoc_of% hq,hy]
    _ = QA.map r ≫ QA.map s ≫ U := by rw [show q = r ≫ s from cochainTop f K,QA.map_comp,Category.assoc]
    _ = _ := by rw [← hs,← Category.assoc,← hr]; simp only [u,Category.assoc]

/-- The comparison computed on the source of the direct image uses the
same global sections before and after replacing global sections by the
sections over the terminal open. -/
theorem derivedGlobalSectionsDirectImage_top {D X : TopCat.{0}} (f : D ⟶ X)
    (L : DerivedCategory.Plus (A D)) :
    (derivedGlobalTopIso X).hom.app ((R f).obj L) ≫
      (additiveDerivedSections_pushforwardIso f).hom.app L =
    (derivedGlobalSectionsDirectImageIso f).hom.app L ≫ (derivedGlobalTopIso D).hom.app L := by
  let I := (InjectiveObject.ι (A D)).mapCochainComplexPlus
  have : (I ⋙ Q D).EssSurj := (CochainComplex.Plus.localizerMorphism (A D)).essSurj_of_hasRightResolutions (Q D)
  let K := (I ⋙ Q D).objPreimage L
  let e := (I ⋙ Q D).objObjPreimageIso L
  let l := whiskerLeft (R f) (derivedGlobalTopIso X).hom ≫ (additiveDerivedSections_pushforwardIso f).hom
  let r := (derivedGlobalSectionsDirectImageIso f).hom ≫ (derivedGlobalTopIso D).hom
  have (n : ℤ) : Injective ((I.obj K).obj.X n) := (K.obj.X n).property
  have h : l.app ((I ⋙ Q D).obj K) = r.app ((I ⋙ Q D).obj K) := atInjective f (I.obj K)
  exact (cancel_epi (((R f) ⋙ G₀ X).mapIso e).hom).mp ((l.naturality e.hom).trans
    ((congrArg (· ≫ (G D).map e.hom) h).trans (r.naturality e.hom).symm))

#print axioms derivedGlobalSectionsDirectImage_top

end
end MumfordUpstream.ClosedGlobalTopNaturality
