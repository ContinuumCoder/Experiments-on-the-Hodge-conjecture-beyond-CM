import MumfordUpstream.RationalDerivedConstantCochainPullback
import MumfordUpstream.RationalOpenGlobalRectangle
import MumfordUpstream.CurveBettiGlobalComparison

/-! A map of actual injective resolutions induces the canonical
restriction on global derived sections, also for open immersions. -/

namespace MumfordUpstream.RationalDerivedGlobalCochainPullback

open CategoryTheory Limits HomologicalComplex TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport Mumford.CurveDerivedPushforward
open MumfordUpstream.RationalOpenCochainPullback MumfordUpstream.RationalDerivedConstantCochainPullback
open MumfordUpstream.RationalResolutionDerivedGlobal MumfordUpstream.RationalOpenGlobalRectangle
open MumfordUpstream.CurveBettiGlobalComparison
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

private abbrev R := ModuleCat.{0} ℚ
private abbrev S := RationalSheaves
private abbrev E := ComplexShape.embeddingUpNat
private abbrev G (X : TopCat.{0}) := rationalSheafSections (⊤ : Opens X)
private abbrev Γ := rationalGlobalSections
private abbrev ΓD := derivedRationalGlobalSections
local instance (X : TopCat.{0}) : HasDerivedCategory (S X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory R := HasDerivedCategory.standard _
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := S X)
private abbrev Qm := DerivedCategory.Plus.Q (C := R)
local instance (X : TopCat.{0}) : (Γ X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) R).isRightAdjoint
local instance (X : TopCat.{0}) : (Γ X).Additive := Functor.additive_of_preserves_binary_products _
local instance (X : TopCat.{0}) : (G X).Additive where map_add := rfl
local instance {X Y : TopCat.{0}} (f : X ⟶ Y) : (rationalSheafPushforward f).Additive where map_add := rfl

variable {X Y : TopCat.{0}} (f : X ⟶ Y)
  (I : InjectiveResolution (constantRationalSheaf X)) (J : InjectiveResolution (constantRationalSheaf Y))

private abbrev P := rationalSheafPushforward f
private abbrev PD := derivedRationalPushforward f
private abbrev F := CochainComplex.Plus.ι R
private abbrev V := mapCochainComplexPlusCompNatIso (P f) (Γ Y) (rationalGlobalSections_pushforwardIso f)

/-- The map on global sections of the original resolution models. -/
def globalCochainPullback :
    (Γ Y).mapCochainComplexPlus.obj (injectiveResolutionPlus J) ⟶
      (Γ X).mapCochainComplexPlus.obj (injectiveResolutionPlus I) :=
  (Γ Y).mapCochainComplexPlus.map (integerCochainPullback f I J) ≫
    (V f).hom.app (injectiveResolutionPlus I)

/-- The map on global sections represents the genuine derived
restriction of the constant sheaf. -/
theorem globalCochainPullback_model (hf : Topology.IsOpenEmbedding f) :
    Qm.map (globalCochainPullback f I J) ≫ (resolutionDerivedGlobalIso I).hom =
      (resolutionDerivedGlobalIso J).hom ≫ rationalSectionsRestriction f hf := by
  let L := injectiveResolutionPlus I
  let K := injectiveResolutionPlus J
  let d := integerCochainPullback f I J
  let a := (injectiveResolutionToSingle I).hom
  let b := (injectiveResolutionToSingle J).hom
  let p := ((P f).rightDerivedFunctorPlusUnit).app L
  let θ := (derivedSections_pushforwardIso f).hom
  let β := (V f).hom.app L
  let G := ΓD Y
  let v := derivedConstantRestriction f
  have hm := derivedConstantRestriction_model f I J
  have hn : Qm.map ((Γ Y).mapCochainComplexPlus.map d) ≫
      (Γ Y).rightDerivedFunctorPlusUnit.app ((P f).mapCochainComplexPlus.obj L) =
    (Γ Y).rightDerivedFunctorPlusUnit.app K ≫ G.map ((Q Y).map d) :=
    (Γ Y).rightDerivedFunctorPlusUnit.naturality d
  have ht : θ.app ((Q X).obj L) ≫ (ΓD X).map a =
      G.map ((PD f).map a) ≫ θ.app (constantRationalComplex X) := (θ.naturality a).symm
  have hUnit := derivedSections_pushforwardIso_unit f L
  change Qm.map (((Γ Y).mapCochainComplexPlus.map d) ≫ β) ≫
      (Γ X).rightDerivedFunctorPlusUnit.app L ≫ (ΓD X).map a =
    ((Γ Y).rightDerivedFunctorPlusUnit.app K ≫ G.map b) ≫ (G.map v ≫ θ.app (constantRationalComplex X))
  rw [Functor.map_comp]
  simp only [Category.assoc]
  rw [← reassoc_of% hUnit,reassoc_of% hn,ht]
  rw [← G.map_comp_assoc,← G.map_comp_assoc,Category.assoc,hm,G.map_comp,Category.assoc]

private abbrev top (U : TopCat.{0}) := (NatIso.mapHomologicalComplex
  (show Γ U ≅ G U from rationalGlobalSections_topIso U) (.up ℤ))

/-- Before deriving, the global model restricts exactly the original
cochains in natural degrees. -/
theorem globalCochainPullback_top :
    globalCochainPullback f I J ≫ (sectionsExtendIso I.cocomplex).hom =
      (sectionsExtendIso J.cocomplex).hom ≫
        ⟨extendMap (((G Y).mapHomologicalComplex (.up ℕ)).map (injectiveCochainPullback f I J)) E⟩ := by
  let LI := injectiveResolutionPlus I
  let LJ := injectiveResolutionPlus J
  let ZI := (P f).mapCochainComplexPlus.obj LI
  let M := ((P f).mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let v := injectiveCochainPullback f I J
  let k := mapExtendCanonicalIso (P f) I.cocomplex E
  let a := (V f).hom.app LI
  have hD : (CochainComplex.Plus.ι (S Y)).map (integerCochainPullback f I J) =
      extendMap v E ≫ k.inv := by
    unfold integerCochainPullback
    rw [Functor.map_comp]
    change extendMap v E ≫ _ = _
    congr 1
  have ha : (F.map a) ≫ (top X).hom.app LI.obj = (top Y).hom.app ZI.obj := by
    apply HomologicalComplex.Hom.ext
    funext n
    change a.hom.f n ≫ (rationalGlobalSections_topIso X).hom.app (LI.obj.X n) =
      (rationalGlobalSections_topIso Y).hom.app ((P f).obj (LI.obj.X n))
    rw [mapCochainComplexPlusCompNatIso_hom_f]
    change (_ ≫ (rationalGlobalSections_topIso X).inv.app _) ≫ _ = _
    rw [Category.assoc,Iso.inv_hom_id_app,Category.comp_id]
    rfl
  let H := (G Y).mapHomologicalComplex (.up ℤ)
  let dZ : LJ.obj ⟶ ZI.obj := (CochainComplex.Plus.ι (S Y)).map (integerCochainPullback f I J)
  have hNat : ((Γ Y).mapHomologicalComplex (.up ℤ)).map dZ ≫ (top Y).hom.app ZI.obj =
      (top Y).hom.app LJ.obj ≫ H.map dZ := (top Y).hom.naturality dZ
  have hComp :
      H.map k.inv ≫ (mapExtendCanonicalIso (G X) I.cocomplex E).hom =
        (mapExtendCanonicalIso (G Y) M E).hom := by
    apply (cancel_epi (H.map k.hom)).mp
    rw [← Category.assoc,← H.map_comp,k.hom_inv_id,H.map_id,Category.id_comp]
    apply HomologicalComplex.Hom.ext
    funext n
    change (mapExtendCanonicalXIso (G X) I.cocomplex (E.r n)).hom =
      (G Y).map (mapExtendCanonicalXIso (P f) I.cocomplex (E.r n)).hom ≫
        (mapExtendCanonicalXIso (G Y) M (E.r n)).hom
    cases h : E.r n with
    | some n =>
      simp only [mapExtendCanonicalXIso,Iso.refl_hom,extend.X]
      exact ((Category.comp_id _).trans ((G Y).map_id ((P f).obj (I.cocomplex.X n)))).symm
    | none => exact (isZero_zero _).eq_of_tgt _ _
  apply F.map_injective
  simp only [globalCochainPullback,Functor.map_comp,Category.assoc]
  rw [sectionsExtendIso_map_hom,sectionsExtendIso_map_hom]
  change ((Γ Y).mapHomologicalComplex (.up ℤ)).map dZ ≫ F.map a ≫ (top X).hom.app LI.obj ≫
      (mapExtendCanonicalIso (G X) I.cocomplex E).hom =
    ((top Y).app LJ.obj).hom ≫ (mapExtendCanonicalIso (G Y) J.cocomplex E).hom ≫
      extendMap (((G Y).mapHomologicalComplex (.up ℕ)).map v) E
  have hDZ : dZ = extendMap v E ≫ k.inv := hD
  rw [reassoc_of% ha, reassoc_of% hNat,hDZ,H.map_comp]
  simp only [Category.assoc]
  rw [hComp,mapExtendCanonicalIso_naturality]
  rfl

#print axioms globalCochainPullback_model
#print axioms globalCochainPullback_top

end
end MumfordUpstream.RationalDerivedGlobalCochainPullback
