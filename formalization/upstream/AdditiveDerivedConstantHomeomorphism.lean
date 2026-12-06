import MumfordUpstream.AdditiveDerivedConstantComposition
import MumfordUpstream.ComplexSupportInjective
import MumfordUpstream.AdditiveGlobalDeck
import MumfordUpstream.SingularResolutionDeck
import MumfordUpstream.PositiveDerivedImageIsomorphism

/-! Neighborhood models related by a homeomorphism give the same derived
restriction of the additive constant sheaf. -/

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
set_option synthInstance.maxHeartbeats 100000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
local instance constantDerivedHomeomorphism (X : TopCat.{0}) : HasDerivedCategory (A X) :=
  HasDerivedCategory.standard _

private abbrev P := @complexSupportPushforward
private abbrev R {X Y : TopCat.{0}} (f : X ⟶ Y) := (P f).rightDerivedFunctorPlus
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev B (X : TopCat.{0}) := complexSupportConstant X
private abbrev E := ComplexShape.embeddingUpIntGE 0
private theorem e_f (n : ℕ) : E.f n = (n : ℤ) := by simp [E, ComplexShape.embeddingUpIntGE]
private abbrev O (X : TopCat.{0}) := (CochainComplex.single₀ (A X)).obj (B X)
private abbrev K (X : TopCat.{0}) := positiveComplex (O X)

local instance constantDerivedHomeomorphismPushforwardAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (P f).Additive := complexSupportPushforward_additive f
local instance constantDerivedHomeomorphismPushforwardInjective {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (P f).PreservesInjectiveObjects := sheafPushforward_preservesInjectiveObjects f

private abbrev kr {X Y : TopCat.{0}} (f : X ⟶ Y) := constantRestriction f (AddCommGrpCat.of ℂ)

private theorem constantRestrictionNat_isIso {X Y : TopCat.{0}} (e : X ≅ Y) :
    IsIso (complexConstantRestrictionNat e.hom) := by
  let h := MumfordUpstream.SingularResolutionDeck.homeomorphism_constantRestriction_isIso e (AddCommGrpCat.of ℂ)
  let r := @asIso _ _ _ _ (kr e.hom) h
  let a := (CochainComplex.single₀ (A Y)).mapIso r
  let b := (singleMapHomologicalComplex (P e.hom) (.up ℕ) 0).app (B X)
  change IsIso (a.hom ≫ b.inv)
  exact inferInstanceAs (IsIso (a.hom ≫ b.inv))

theorem derivedComplexConstantRestriction_isIso {X Y : TopCat.{0}} (e : X ≅ Y) :
    IsIso (derivedComplexConstantRestriction e.hom) := by
  letI : (P e.hom).IsEquivalence :=
    (MumfordUpstream.AdditiveGlobalDeck.additivePushforwardEquivalence e).isEquivalence_functor
  letI : IsIso (complexConstantRestrictionNat e.hom) := constantRestrictionNat_isIso e
  rw [derivedComplexConstantRestriction_readout]
  exact positiveCochainToRightDerivedPushforward_isIso (P e.hom) (complexConstantRestrictionNat e.hom)

#print axioms derivedComplexConstantRestriction_isIso

/-- Identify derived open restrictions when the source of the open inclusion
is given by a homeomorphic model.  The comparison preserves constant pullback. -/
def derivedRestrictionViaHomeomorphism {X Y : TopCat.{0}} (U : Opens Y)
    (e : X ≅ (Opens.toTopCat Y).obj U) :
    (R (e.hom ≫ U.inclusion')).obj ((Q X).obj (K X)) ≅
      (R U.inclusion').obj (additiveConstantInDerived ((Opens.toTopCat Y).obj U)) :=
  (additiveDerivedPushforwardComposition e.hom U.inclusion').app _ ≪≫
    (R U.inclusion').mapIso
      ((@asIso _ _ _ _ (derivedComplexConstantRestriction e.hom) (derivedComplexConstantRestriction_isIso e)).symm
        ≪≫ constantEmbeddingChange ((Opens.toTopCat Y).obj U))

theorem derivedRestrictionViaHomeomorphism_constants {X Y : TopCat.{0}} (U : Opens Y)
    (e : X ≅ (Opens.toTopCat Y).obj U) :
    derivedComplexConstantRestriction (e.hom ≫ U.inclusion') ≫ (derivedRestrictionViaHomeomorphism U e).hom =
      (constantEmbeddingChange Y).hom ≫ additiveDerivedConstantRestriction Y U := by
  let c := @asIso _ _ _ _ (derivedComplexConstantRestriction e.hom) (derivedComplexConstantRestriction_isIso e)
  let a := (additiveDerivedPushforwardComposition e.hom U.inclusion').hom.app ((Q X).obj (K X))
  let b := constantEmbeddingChange ((Opens.toTopCat Y).obj U)
  let r := R U.inclusion'
  have h₁ : derivedComplexConstantRestriction (e.hom ≫ U.inclusion') ≫ a =
      derivedComplexConstantRestriction U.inclusion' ≫ r.map c.hom := derivedComplexConstantRestriction_comp _ _
  change derivedComplexConstantRestriction (e.hom ≫ U.inclusion') ≫
      (a ≫ r.map (c.inv ≫ b.hom)) = _
  rw [← Category.assoc,h₁,Category.assoc,← r.map_comp,← Category.assoc,c.hom_inv_id,Category.id_comp]
  exact derivedComplexConstantRestriction_open Y U

/-- Use a presented open inclusion in the homeomorphic comparison. -/
def derivedRestrictionThroughHomeomorphism {X Y : TopCat.{0}} (U : Opens Y)
    (e : X ≅ (Opens.toTopCat Y).obj U) (j : X ⟶ Y) (h : j = e.hom ≫ U.inclusion') :
    (R j).obj ((Q X).obj (K X)) ≅
      (R U.inclusion').obj (additiveConstantInDerived ((Opens.toTopCat Y).obj U)) :=
  eqToIso (congrArg (fun f => (R f).obj ((Q X).obj (K X))) h) ≪≫ derivedRestrictionViaHomeomorphism U e

theorem derivedRestrictionThroughHomeomorphism_constants {X Y : TopCat.{0}} (U : Opens Y)
    (e : X ≅ (Opens.toTopCat Y).obj U) (j : X ⟶ Y) (h : j = e.hom ≫ U.inclusion') :
    derivedComplexConstantRestriction j ≫ (derivedRestrictionThroughHomeomorphism U e j h).hom =
      (constantEmbeddingChange Y).hom ≫ additiveDerivedConstantRestriction Y U := by
  subst j
  simpa only [derivedRestrictionThroughHomeomorphism,eqToIso_refl,Iso.trans_hom,Iso.refl_hom,Category.id_comp]
    using derivedRestrictionViaHomeomorphism_constants U e

#print axioms derivedRestrictionViaHomeomorphism_constants
#print axioms derivedRestrictionThroughHomeomorphism_constants

end
end MumfordUpstream.ComplexSupportInjective
