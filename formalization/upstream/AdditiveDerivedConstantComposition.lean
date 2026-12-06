import MumfordUpstream.PositiveCochainDerivedDirectImage
import MumfordUpstream.ComplexSupportInjective
import MumfordUpstream.DerivedPushforwardCoefficient
import MumfordUpstream.ZariskiLowDegreeLeray

/-! Genuine restriction of standard complex constants is compatible
with composition of arbitrary continuous maps in the derived category. -/

namespace MumfordUpstream.ComplexSupportInjective

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open MumfordUpstream.PositiveCochainDerivedDirectImage
open MumfordUpstream.ZariskiLowDegreeLeray
open Mumford.DeligneIntersectionComplex
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicTopology.Support.SheafCohomology.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
local instance constantDerivedComposition (X : TopCat.{0}) : HasDerivedCategory (A X) :=
  HasDerivedCategory.standard _

private abbrev P := @complexSupportPushforward
private abbrev R {X Y : TopCat.{0}} (f : X ⟶ Y) := (P f).rightDerivedFunctorPlus
private abbrev pc {X Y : TopCat.{0}} (f : X ⟶ Y) := (P f).mapCochainComplexPlus
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev B (X : TopCat.{0}) := complexSupportConstant X
private abbrev E := ComplexShape.embeddingUpIntGE 0
private theorem e_f (n : ℕ) : E.f n = (n : ℤ) := by simp [E, ComplexShape.embeddingUpIntGE]

private theorem positiveZeroEmbedding_eq_nat : E = ComplexShape.embeddingUpNat := by
  change ComplexShape.embeddingUpIntGE 0 = ComplexShape.embeddingUpNat
  unfold ComplexShape.embeddingUpIntGE ComplexShape.embeddingUpNat ComplexShape.Embedding.mk'
  congr 1
  funext n
  exact zero_add (n : ℤ)
private abbrev O (X : TopCat.{0}) := (CochainComplex.single₀ (A X)).obj (B X)
private abbrev K (X : TopCat.{0}) := positiveComplex (O X)

local instance constantDerivedCompositionPushforwardAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (P f).Additive := complexSupportPushforward_additive f
local instance constantDerivedCompositionPushforwardInjective {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (P f).PreservesInjectiveObjects := sheafPushforward_preservesInjectiveObjects f

private abbrev unit {X Y : TopCat.{0}} (f : X ⟶ Y) := (P f).rightDerivedFunctorPlusUnit
private abbrev kr {X Y : TopCat.{0}} (f : X ⟶ Y) := constantRestriction f (AddCommGrpCat.of ℂ)

private def constantRestrictionPositive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    K Y ⟶ (pc f).obj (K X) :=
  ⟨extendMap (complexConstantRestrictionNat f) E ≫ (mapExtendCanonicalIso (P f) (O X) E).inv⟩

private theorem complexConstantRestrictionNat_f_zero {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (complexConstantRestrictionNat f).f 0 = kr f := by
  simp only [complexConstantRestrictionNat,comp_f,CochainComplex.single₀_map_f_zero,
    singleMapHomologicalComplex_inv_app_self,CochainComplex.single₀ObjXSelf,Iso.refl_hom,Iso.refl_inv]
  change kr f ≫ 𝟙 _ ≫ (P f).map (𝟙 (B X)) = kr f
  rw [(P f).map_id,Category.id_comp,Category.comp_id]

private theorem constantRestrictionPositive_zero {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (constantRestrictionPositive f).hom.f 0 =
      ((O Y).extendXIso E (e_f 0)).hom ≫ kr f ≫ (P f).map ((O X).extendXIso E (e_f 0)).inv := by
  let D := mapExtendCanonicalIso (P f) (O X) E
  let a := (O Y).extendXIso E (e_f 0)
  let b := (O X).extendXIso E (e_f 0)
  let c := (((P f).mapHomologicalComplex (.up ℕ)).obj (O X)).extendXIso E (e_f 0)
  have h : D.inv.f 0 = c.hom ≫ (P f).map b.inv := by
    apply (cancel_epi (D.hom.f 0)).mp
    have hd : D.hom.f 0 ≫ D.inv.f 0 = 𝟙 _ :=
      congrArg (fun u => u.f (0:ℤ)) D.hom_inv_id
    have hD : D.hom.f 0 = (P f).map b.hom ≫ c.inv :=
      mapExtendCanonicalIso_hom_f (P f) (O X) E (e_f 0)
    rw [hd,hD,Category.assoc,c.inv_hom_id_assoc,← (P f).map_comp,b.hom_inv_id,(P f).map_id]
    rfl
  change ((extendMap (complexConstantRestrictionNat f) E) ≫ D.inv).f 0 =
    a.hom ≫ kr f ≫ (P f).map b.inv
  have hw : (extendMap (complexConstantRestrictionNat f) E).f 0 =
      a.hom ≫ (complexConstantRestrictionNat f).f 0 ≫ c.inv :=
    extendMap_f _ E (e_f 0)
  rw [comp_f,hw,complexConstantRestrictionNat_f_zero,h]
  simp only [Category.assoc,c.inv_hom_id_assoc]

private theorem constantRestrictionPositive_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    constantRestrictionPositive (f ≫ g) =
      constantRestrictionPositive g ≫ (pc g).map (constantRestrictionPositive f) := by
  apply (CochainComplex.Plus.ι (A Z)).map_injective
  apply HomologicalComplex.Hom.ext
  funext n
  by_cases hn : n = 0
  · subst n
    change (constantRestrictionPositive (f ≫ g)).hom.f 0 =
      (constantRestrictionPositive g).hom.f 0 ≫ (P g).map ((constantRestrictionPositive f).hom.f 0)
    simp only [constantRestrictionPositive_zero,constantRestriction_comp,Category.assoc,(P g).map_comp]
    rw [← (P g).map_comp_assoc,Iso.inv_hom_id,(P g).map_id,Category.id_comp]
    rfl
  · by_cases hn' : 0 ≤ n
    · obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le hn'
      have h : m ≠ 0 := fun h => hn (by simp [h])
      exact ((O Z).extendXIso E (e_f m)).isZero_iff.mpr
        (isZero_single_obj_X (.up ℕ) 0 (B Z) m h) |>.eq_of_src _ _
    · exact ((O Z).isZero_extend_X E n (fun m hm => hn' (by rw [← hm,e_f]; omega))).eq_of_src _ _

/-- The actual restriction of additive standard complex constants along a
continuous map, with the direct-image unit. -/
def derivedComplexConstantRestriction {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (Q Y).obj (K Y) ⟶ (R f).obj ((Q X).obj (K X)) :=
  (Q Y).map (constantRestrictionPositive f) ≫ (unit f).app (K X)

theorem derivedComplexConstantRestriction_readout {X Y : TopCat.{0}} (f : X ⟶ Y) :
    derivedComplexConstantRestriction f =
      positiveCochainToRightDerivedPushforward (P f) (O Y) (O X) (complexConstantRestrictionNat f) := rfl

private abbrev Emb := (ComplexShape.up ℕ).Embedding (ComplexShape.up ℤ)
private abbrev Nonnegative (e : Emb) := ∀ n, 0 ≤ e.f n

private def constantPlusWithEmbedding (X : TopCat.{0}) (e : Emb) (he : Nonnegative e) :
    CochainComplex.Plus (A X) := by
  refine ⟨(O X).extend e,⟨0,?_⟩⟩
  apply (CochainComplex.isStrictlyGE_iff _ _).mpr
  intro n hn
  exact (O X).isZero_extend_X e n (fun j hj => not_le_of_gt hn (hj ▸ he j))

private def constantWithEmbeddingRestricted {X Y : TopCat.{0}} (f : X ⟶ Y) (e : Emb)
    (he : Nonnegative e) :
    constantPlusWithEmbedding Y e he ⟶ (pc f).obj (constantPlusWithEmbedding X e he) :=
  ⟨extendMap (complexConstantRestrictionNat f) e ≫ (mapExtendCanonicalIso (P f) (O X) e).inv⟩

private def constantEmbeddingIso (X : TopCat.{0}) {e e' : Emb} (h : e = e')
    (he : Nonnegative e) (he' : Nonnegative e') :
    constantPlusWithEmbedding X e he ≅ constantPlusWithEmbedding X e' he' :=
  (CochainComplex.Plus.fullyFaithfulι (A X)).preimageIso
    (eqToIso (congrArg ((O X).extend ·) h))

private theorem constantWithEmbeddingRestricted_change {X Y : TopCat.{0}} (f : X ⟶ Y)
    {e e' : Emb} (h : e = e') (he : Nonnegative e) (he' : Nonnegative e') :
    constantWithEmbeddingRestricted f e he ≫ (pc f).map (constantEmbeddingIso X h he he').hom =
      (constantEmbeddingIso Y h he he').hom ≫ constantWithEmbeddingRestricted f e' he' := by
  subst e'
  have hi (Z : TopCat.{0}) : (constantEmbeddingIso Z rfl he he).hom = 𝟙 _ := by
    apply (CochainComplex.Plus.ι (A Z)).map_injective
    change (eqToIso (rfl : (O Z).extend e = _)).hom = 𝟙 _
    rfl
  rw [hi X,hi Y,(pc f).map_id,Category.id_comp,Category.comp_id]

private theorem positiveZeroNonnegative : Nonnegative E := fun n => by rw [e_f]; omega
private theorem embeddingUpNatNonnegative : Nonnegative ComplexShape.embeddingUpNat := fun n =>
  Int.natCast_nonneg n

/-- Change the integer embedding in the standard constant resolution. -/
def constantEmbeddingChange (X : TopCat.{0}) :
    (Q X).obj (K X) ≅ additiveConstantInDerived X :=
  (Q X).mapIso (constantEmbeddingIso X positiveZeroEmbedding_eq_nat
    positiveZeroNonnegative embeddingUpNatNonnegative)

/-- Geometric restriction in the integer indexing convention of the
ordinary singular resolution. -/
def derivedComplexConstantRestrictionNatEmbedding {X Y : TopCat.{0}} (f : X ⟶ Y) :
    additiveConstantInDerived Y ⟶ (R f).obj (additiveConstantInDerived X) :=
  (Q Y).map (constantWithEmbeddingRestricted f ComplexShape.embeddingUpNat embeddingUpNatNonnegative) ≫
    (unit f).app (constantPlusWithEmbedding X ComplexShape.embeddingUpNat embeddingUpNatNonnegative)

theorem derivedComplexConstantRestriction_to_natEmbedding {X Y : TopCat.{0}} (f : X ⟶ Y) :
    derivedComplexConstantRestriction f ≫ (R f).map (constantEmbeddingChange X).hom =
      (constantEmbeddingChange Y).hom ≫ derivedComplexConstantRestrictionNatEmbedding f := by
  let h := positiveZeroEmbedding_eq_nat
  let a := (constantEmbeddingIso X h positiveZeroNonnegative embeddingUpNatNonnegative).hom
  let b := (constantEmbeddingIso Y h positiveZeroNonnegative embeddingUpNatNonnegative).hom
  let u := constantWithEmbeddingRestricted f E positiveZeroNonnegative
  let v := constantWithEmbeddingRestricted f ComplexShape.embeddingUpNat embeddingUpNatNonnegative
  let t := (unit f).app (constantPlusWithEmbedding X ComplexShape.embeddingUpNat embeddingUpNatNonnegative)
  have hn : (unit f).app (K X) ≫ (R f).map ((Q X).map a) = (Q Y).map ((pc f).map a) ≫ t :=
    ((unit f).naturality a).symm
  change ((Q Y).map u ≫ (unit f).app (K X)) ≫ (R f).map ((Q X).map a) =
    (Q Y).map b ≫ (Q Y).map v ≫ t
  rw [Category.assoc,hn,← (Q Y).map_comp_assoc,
    constantWithEmbeddingRestricted_change f h positiveZeroNonnegative embeddingUpNatNonnegative,
    (Q Y).map_comp,Category.assoc]

theorem derivedComplexConstantRestrictionNatEmbedding_cochain {X Y : TopCat.{0}} (f : X ⟶ Y) :
    derivedComplexConstantRestrictionNatEmbedding f =
      (Q Y).map (show constantPlusWithEmbedding Y ComplexShape.embeddingUpNat embeddingUpNatNonnegative ⟶
          (pc f).obj (constantPlusWithEmbedding X ComplexShape.embeddingUpNat embeddingUpNatNonnegative) from
          ⟨extendMap (complexConstantRestrictionNat f) ComplexShape.embeddingUpNat ≫
            (mapExtendCanonicalIso (P f) (O X) ComplexShape.embeddingUpNat).inv⟩) ≫
        (unit f).app (constantPlusWithEmbedding X ComplexShape.embeddingUpNat embeddingUpNatNonnegative) := rfl

theorem derivedComplexConstantRestriction_open (X : TopCat.{0}) (U : Opens X) :
    derivedComplexConstantRestriction U.inclusion' ≫
        (R U.inclusion').map (constantEmbeddingChange ((Opens.toTopCat X).obj U)).hom =
      (constantEmbeddingChange X).hom ≫ additiveDerivedConstantRestriction X U := by
  exact derivedComplexConstantRestriction_to_natEmbedding U.inclusion'

/-- The comparison for a composite of continuous direct images. -/
def additiveDerivedPushforwardComposition {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    R (f ≫ g) ≅ R f ⋙ R g :=
  rightDerivedCompositionIsoOfPreservesInjectives (P f) (P g)

theorem derivedComplexConstantRestriction_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    derivedComplexConstantRestriction (f ≫ g) ≫
        (additiveDerivedPushforwardComposition f g).hom.app ((Q X).obj (K X)) =
      derivedComplexConstantRestriction g ≫ (R g).map (derivedComplexConstantRestriction f) := by
  let u := (unit f).app (K X)
  let v := (unit g).app ((pc f).obj (K X))
  let w := (unit g).app (K Y)
  let c := (Q Y).map (constantRestrictionPositive f)
  let e := (Q Z).map (constantRestrictionPositive g)
  let k := (Q Z).map ((pc g).map (constantRestrictionPositive f))
  have h : (unit (f ≫ g)).app (K X) ≫ (additiveDerivedPushforwardComposition f g).hom.app
      ((Q X).obj (K X)) = v ≫ (R g).map u :=
    rightDerivedCompositionOfPreservesInjectives_unit_app (P f) (P g) (K X)
  have hc : k ≫ v = w ≫ (R g).map c := (unit g).naturality _
  change ((Q Z).map (constantRestrictionPositive (f ≫ g)) ≫ (unit (f ≫ g)).app (K X)) ≫
    (additiveDerivedPushforwardComposition f g).hom.app ((Q X).obj (K X)) =
      (e ≫ w) ≫ (R g).map (c ≫ u)
  rw [constantRestrictionPositive_comp,(Q Z).map_comp,(R g).map_comp]
  simp only [Category.assoc]
  change e ≫ k ≫ (unit (f ≫ g)).app (K X) ≫
      (additiveDerivedPushforwardComposition f g).hom.app ((Q X).obj (K X)) = _
  exact (congrArg (e ≫ k ≫ ·) h).trans
    (congrArg (e ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (R g).map u) hc).trans (Category.assoc _ _ _))))

#print axioms derivedComplexConstantRestriction_comp
#print axioms derivedComplexConstantRestriction_open

end
end MumfordUpstream.ComplexSupportInjective
