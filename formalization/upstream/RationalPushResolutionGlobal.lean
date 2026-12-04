import MumfordUpstream.RationalPushResolutionSingle
import MumfordUpstream.RationalOpenGlobalRectangle
import MumfordUpstream.RationalRegularDerivedTransport
import MumfordUpstream.CurveBettiGlobalComparison
import MumfordUpstream.MapExtendHomologyCompatibility

/-! The canonical homeomorphism on derived sections is represented by
the ordinary map of augmented resolutions and whole-space sections. -/

namespace MumfordUpstream.RationalPushResolutionGlobal

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open MumfordUpstream.RationalInjectiveHomeomorphism MumfordUpstream.RationalResolutionDerivedGlobal
open MumfordUpstream.RationalPushResolutionPlus MumfordUpstream.RationalPushResolutionSingle
open MumfordUpstream.RationalOpenGlobalRectangle MumfordUpstream.RationalRegularDerivedTransport
open MumfordUpstream.CurveBettiGlobalComparison MumfordUpstream.MapExtendHomologyCompatibility
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private abbrev S := RationalSheaves
private abbrev M := ModuleCat.{0} ℚ
private abbrev Γ := rationalGlobalSections
private abbrev D := derivedRationalGlobalSections

local instance (X : TopCat.{0}) : HasDerivedCategory (S X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory M := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (Γ X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) M).isRightAdjoint
local instance (X : TopCat.{0}) : (Γ X).Additive := Functor.additive_of_preserves_binary_products _

private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := S X)
private abbrev QM := DerivedCategory.Plus.Q (C := M)

variable {X Y : TopCat.{0}} (e : X ≅ Y)

private abbrev P := rationalSheafPushforward e.hom
private abbrev R := derivedRationalPushforward e.hom
local instance : (P e).Additive where map_add := rfl
local instance : (P e).IsEquivalence := (rationalSheafPushforwardEquivalence e).isEquivalence_functor

private abbrev α := mapCochainComplexPlusCompNatIso (P e) (Γ Y) (rationalGlobalSections_pushforwardIso e.hom)
private abbrev θ := derivedSections_pushforwardIso e.hom
private abbrev τ {A : S X} := rightDerivedSingleTransport (P e) (Iso.refl ((P e).obj A)) 0
private abbrev g (X : TopCat.{0}) := (Γ X).mapCochainComplexPlus

/-- The actual sections of the pushed resolution are the same as
the sections on its original space, with the integer model transported. -/
def pushResolutionSectionsIso {A : S X} (I : InjectiveResolution A) :
    (g Y).obj (injectiveResolutionPlus (pushforwardInjectiveResolution e I)) ≅
      (g X).obj (injectiveResolutionPlus I) :=
  (g Y).mapIso (pushResolutionPlusIso e I).symm ≪≫ (α e).app (injectiveResolutionPlus I)

theorem pushResolutionSectionsIso_normalized {A : S X} (I : InjectiveResolution A) :
    QM.map (pushResolutionSectionsIso e I).hom ≫ (resolutionDerivedGlobalIso I).hom =
    (resolutionDerivedGlobalIso (pushforwardInjectiveResolution e I)).hom ≫
      (D Y).map (τ e (A := A)).inv ≫ (θ e).hom.app ((DerivedCategory.Plus.singleFunctor (S X) 0).obj A) := by
  let J := pushforwardInjectiveResolution e I
  let L := injectiveResolutionPlus I
  let K := injectiveResolutionPlus J
  let N := (P e).mapCochainComplexPlus.obj L
  let p := (pushResolutionPlusIso e I)
  let d := (injectiveResolutionToSingle I).hom
  let d' := (injectiveResolutionToSingle J).hom
  let F := D Y
  let H := D X
  let c := (α e).hom.app L
  let t := τ e (A := A)
  let a := (Γ Y).rightDerivedFunctorPlusUnit.app N
  let b := (P e).rightDerivedFunctorPlusUnit.app L
  let u := (Γ X).rightDerivedFunctorPlusUnit.app L
  let v := (Γ Y).rightDerivedFunctorPlusUnit.app K
  have hP := pushResolutionToSingle_normalized e I
  have hD : (Q Y).map p.inv ≫ b ≫ (R e).map d = d' ≫ t.inv := by
    apply (cancel_mono t.hom).mp
    simp only [Category.assoc, t.inv_hom_id, Category.comp_id]
    rw [← hP, ← (Q Y).map_comp_assoc, p.inv_hom_id, (Q Y).map_id, Category.id_comp]
  have hU : a ≫ F.map b ≫ (θ e).hom.app ((Q X).obj L) = QM.map c ≫ u :=
    derivedSections_pushforwardIso_unit e.hom L
  have hG : QM.map ((g Y).map p.inv) ≫ a = v ≫ F.map ((Q Y).map p.inv) :=
    (Γ Y).rightDerivedFunctorPlusUnit.naturality p.inv
  have hN : F.map ((R e).map d) ≫ (θ e).hom.app ((DerivedCategory.Plus.singleFunctor (S X) 0).obj A) =
    (θ e).hom.app ((Q X).obj L) ≫ H.map d := (θ e).hom.naturality d
  let z := QM.map ((g Y).map p.inv)
  let t₀ := (θ e).hom.app ((Q X).obj L)
  let t₁ := (θ e).hom.app ((DerivedCategory.Plus.singleFunctor (S X) 0).obj A)
  change QM.map ((g Y).map p.inv ≫ c) ≫ u ≫ H.map d =
    (v ≫ F.map d') ≫ F.map t.inv ≫ t₁
  calc
    _ = z ≫ (QM.map c ≫ u) ≫ H.map d := by rw [QM.map_comp]; simp only [Category.assoc]; rfl
    _ = (z ≫ a) ≫ F.map b ≫ (t₀ ≫ H.map d) := by rw [← hU]; simp only [Category.assoc]; rfl
    _ = (v ≫ F.map ((Q Y).map p.inv)) ≫ F.map b ≫ (F.map ((R e).map d) ≫ t₁) := by
      rw [hG, ← hN]
    _ = v ≫ F.map ((Q Y).map p.inv ≫ b ≫ (R e).map d) ≫ t₁ := by
      simp only [Functor.map_comp, Category.assoc]
    _ = _ := by rw [hD, F.map_comp]; simp only [Category.assoc]

private abbrev E := ComplexShape.embeddingUpNat
private abbrev topSections (X : TopCat.{0}) := rationalSheafSections (⊤ : Opens X)

local instance namedTopSectionsAdditive (X : TopCat.{0}) : (topSections X).Additive where map_add := rfl

private abbrev sectionsIso {X : TopCat.{0}} (L : CochainComplex (S X) ℤ) :=
  (NatIso.mapHomologicalComplex (show Γ X ≅ topSections X from rationalGlobalSections_topIso X) (.up ℤ)).app L

private theorem globalComparison_top (L : CochainComplex.Plus (S X)) :
    ((α e).hom.app L).hom ≫ (sectionsIso L.obj).hom =
      (sectionsIso ((P e).mapCochainComplexPlus.obj L).obj).hom := by
  apply HomologicalComplex.Hom.ext
  funext n
  let a := (rationalGlobalSections_topIso Y).hom.app ((P e).obj (L.obj.X n))
  let b := (rationalGlobalSections_topIso X).app (L.obj.X n)
  change ((α e).hom.app L).hom.f n ≫ b.hom = a
  rw [mapCochainComplexPlusCompNatIso_hom_f]
  change (a ≫ 𝟙 _ ≫ b.inv) ≫ b.hom = a
  simp only [Category.assoc, Category.id_comp, Iso.inv_hom_id, Category.comp_id]

/-- Whole-space pushforward is the identity on the resulting sections
of a fixed natural-degree resolution. -/
theorem pushResolutionSectionsIso_top {A : S X} (I : InjectiveResolution A) :
    (pushResolutionSectionsIso e I).hom ≫ (sectionsExtendIso I.cocomplex).hom =
      (sectionsExtendIso (pushforwardInjectiveResolution e I).cocomplex).hom := by
  let J := pushforwardInjectiveResolution e I
  let K := injectiveResolutionPlus I
  let L := injectiveResolutionPlus J
  let N := (P e).mapCochainComplexPlus.obj K
  let t := pushResolutionPlusIso e I
  let c := (α e).hom.app K
  let X₀ := topSections X
  let Y₀ := topSections Y
  let : X₀.Additive := ⟨by intros; rfl⟩
  let : Y₀.Additive := ⟨by intros; rfl⟩
  let s := (sectionsIso K.obj).hom
  let u := (sectionsIso L.obj).hom
  let v := (sectionsIso N.obj).hom
  let extX := mapExtendCanonicalIso X₀ I.cocomplex E
  let extY := mapExtendCanonicalIso Y₀ J.cocomplex E
  let H := (Y₀.mapHomologicalComplex (.up ℤ))
  let γ : Γ Y ≅ Y₀ := rationalGlobalSections_topIso Y
  have hS : ((Γ Y).mapHomologicalComplex (.up ℤ)).map t.inv.hom ≫ v = u ≫ H.map t.inv.hom :=
    (NatIso.mapHomologicalComplex γ (.up ℤ)).hom.naturality t.inv.hom
  have hV : t.hom.hom = (mapExtendCanonicalIso (P e) I.cocomplex E).hom := by
    change (CochainComplex.Plus.ι (S Y)).map t.hom = _
    exact (CochainComplex.Plus.fullyFaithfulι (S Y)).map_preimage (X := N) (Y := L)
      (mapExtendCanonicalIso (P e) I.cocomplex E).hom
  have hC : H.map t.hom.hom ≫ extY.hom = extX.hom := by
    rw [hV]
    exact mapExtendCanonicalIso_composition (P e) I.cocomplex E Y₀
  have hE : H.map t.inv.hom ≫ extX.hom = extY.hom := by
    rw [← hC, ← H.map_comp_assoc]
    have hT : t.inv.hom ≫ t.hom.hom = 𝟙 _ :=
      ((CochainComplex.Plus.ι (S Y)).congr_map t.inv_hom_id)
    rw [hT, H.map_id, Category.id_comp]
  apply (CochainComplex.Plus.ι M).map_injective
  rw [Functor.map_comp, sectionsExtendIso_map_hom, sectionsExtendIso_map_hom]
  change (((Γ Y).mapHomologicalComplex (.up ℤ)).map t.inv.hom ≫ c.hom) ≫ (s ≫ extX.hom) = u ≫ extY.hom
  calc
    _ = (((Γ Y).mapHomologicalComplex (.up ℤ)).map t.inv.hom ≫ (c.hom ≫ s)) ≫ extX.hom := by
      simp only [Category.assoc]
    _ = _ := by rw [globalComparison_top e K, hS, Category.assoc, hE]

#print axioms pushResolutionSectionsIso_normalized
#print axioms pushResolutionSectionsIso_top

end
end MumfordUpstream.RationalPushResolutionGlobal
