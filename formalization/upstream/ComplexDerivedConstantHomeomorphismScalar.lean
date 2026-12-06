import MumfordUpstream.AdditiveDerivedConstantHomeomorphism
import MumfordUpstream.ComplexDerivedConstantScalar
import MumfordUpstream.AbsoluteInjectiveIntegerAugmentation

/-! A homeomorphic model of an open preserves multiplication on the
standard additive complex constants in the localization sequence. -/

namespace MumfordUpstream.ComplexSupportInjective

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex MumfordUpstream.ZariskiLowDegreeLeray
open MumfordUpstream.PositiveCochainDerivedDirectImage
open MumfordUpstream.AbsoluteInjectiveIntegerAugmentation
open OAI.AlgebraicTopology.Support.SheafCohomology.TopCat.Sheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := complexSupportPushforward f
private abbrev E := ComplexShape.embeddingUpIntGE 0
private abbrev E' := ComplexShape.embeddingUpNat
private abbrev O (X : TopCat.{0}) := (CochainComplex.single₀ (A X)).obj (complexSupportConstant X)
private abbrev K (X : TopCat.{0}) := positiveComplex (O X)
private abbrev K' (X : TopCat.{0}) : CochainComplex.Plus (A X) := ⟨(O X).extend E',⟨0,inferInstance⟩⟩
local instance homeomorphismScalarDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance homeomorphismScalarPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive :=
  complexSupportPushforward_additive f
local instance homeomorphismScalarPushInjective {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).PreservesInjectiveObjects :=
  sheafPushforward_preservesInjectiveObjects f
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev R {X Y : TopCat.{0}} (f : X ⟶ Y) := (P f).rightDerivedFunctorPlus

private abbrev constantNatScalar (X : TopCat.{0}) (a : ℂ) : K' X ⟶ K' X :=
  ⟨extendMap (complexStandardConstantScalar X a) E'⟩

/-- Multiplication by a scalar on the additive constant complex in the
integer indexing convention of ordinary localization. -/
def complexAdditiveConstantDerivedScalar (X : TopCat.{0}) (a : ℂ) :
    additiveConstantInDerived X ⟶ additiveConstantInDerived X :=
  (Q X).map (constantNatScalar X a)

private theorem extendMap_change_embedding {C : Type*} [Category C] [Abelian C]
    {L : CochainComplex C ℕ} (g : L ⟶ L)
    {d d' : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℤ)} (h : d = d') :
    extendMap g d ≫ (eqToIso (congrArg (L.extend ·) h)).hom =
      (eqToIso (congrArg (L.extend ·) h)).hom ≫ extendMap g d' := by
  subst d'
  simp

theorem constantEmbeddingChange_scalar (X : TopCat.{0}) (a : ℂ) :
    complexStandardConstantDerivedScalar X a ≫ (constantEmbeddingChange X).hom =
      (constantEmbeddingChange X).hom ≫ complexAdditiveConstantDerivedScalar X a := by
  let e : K X ≅ K' X := (CochainComplex.Plus.fullyFaithfulι (A X)).preimageIso
    (eqToIso (congrArg ((O X).extend ·) embeddingUpIntGE_zero_eq_nat))
  let q := Q X
  let g := complexStandardConstantScalar X a
  change q.map (positiveComplexMap g) ≫ q.map e.hom = q.map e.hom ≫ q.map (constantNatScalar X a)
  rw [← q.map_comp,← q.map_comp]
  apply congrArg q.map
  apply (CochainComplex.Plus.ι (A X)).map_injective
  exact extendMap_change_embedding g embeddingUpIntGE_zero_eq_nat

private theorem swapIsoScalar {C : Type*} [Category C] {X Y : C}
    (e : X ≅ Y) (a : X ⟶ X) (b : Y ⟶ Y) (h : a ≫ e.hom = e.hom ≫ b) :
    b ≫ e.inv = e.inv ≫ a := by
  apply (cancel_epi e.hom).mp
  rw [← Category.assoc,← h,Category.assoc,e.hom_inv_id,Category.comp_id,e.hom_inv_id_assoc]

theorem derivedRestrictionViaHomeomorphism_scalar {X Y : TopCat.{0}} (U : Opens Y)
    (e : X ≅ (Opens.toTopCat Y).obj U) (a : ℂ) :
    (R (e.hom ≫ U.inclusion')).map (complexStandardConstantDerivedScalar X a) ≫
      (derivedRestrictionViaHomeomorphism U e).hom =
      (derivedRestrictionViaHomeomorphism U e).hom ≫
        (R U.inclusion').map (complexAdditiveConstantDerivedScalar ((Opens.toTopCat Y).obj U) a) := by
  let V := (Opens.toTopCat Y).obj U
  let r := R U.inclusion'
  let pe := R e.hom
  let c := @asIso _ _ _ _ (derivedComplexConstantRestriction e.hom) (derivedComplexConstantRestriction_isIso e)
  let k := constantEmbeddingChange V
  let ν := (additiveDerivedPushforwardComposition e.hom U.inclusion').hom
  let u := complexStandardConstantDerivedScalar X a
  let v := complexStandardConstantDerivedScalar V a
  let w := complexAdditiveConstantDerivedScalar V a
  let h := ν.app ((Q X).obj (K X))
  have hc : v ≫ c.hom = c.hom ≫ pe.map u := complexStandardConstantDerivedScalar_restrict e.hom a
  have h₁ : pe.map u ≫ c.inv = c.inv ≫ v := swapIsoScalar c v (pe.map u) hc
  have h₂ : v ≫ k.hom = k.hom ≫ w := constantEmbeddingChange_scalar V a
  have h₃ : pe.map u ≫ (c.inv ≫ k.hom) = (c.inv ≫ k.hom) ≫ w := by
    rw [← Category.assoc,h₁,Category.assoc,h₂,Category.assoc]
  have hn : (R (e.hom ≫ U.inclusion')).map u ≫ h = h ≫ r.map (pe.map u) := ν.naturality u
  change (R (e.hom ≫ U.inclusion')).map u ≫ (h ≫ r.map (c.inv ≫ k.hom)) =
    (h ≫ r.map (c.inv ≫ k.hom)) ≫ r.map w
  rw [← Category.assoc,hn,Category.assoc,← r.map_comp,h₃,r.map_comp,Category.assoc]

theorem derivedRestrictionThroughHomeomorphism_scalar {X Y : TopCat.{0}} (U : Opens Y)
    (e : X ≅ (Opens.toTopCat Y).obj U) (j : X ⟶ Y) (h : j = e.hom ≫ U.inclusion') (a : ℂ) :
    (R j).map (complexStandardConstantDerivedScalar X a) ≫
      (derivedRestrictionThroughHomeomorphism U e j h).hom =
      (derivedRestrictionThroughHomeomorphism U e j h).hom ≫
        (R U.inclusion').map (complexAdditiveConstantDerivedScalar ((Opens.toTopCat Y).obj U) a) := by
  subst j
  simpa only [derivedRestrictionThroughHomeomorphism,eqToIso_refl,Iso.trans_hom,Iso.refl_hom,Category.id_comp]
    using derivedRestrictionViaHomeomorphism_scalar U e a

#print axioms constantEmbeddingChange_scalar
#print axioms derivedRestrictionThroughHomeomorphism_scalar

end
end MumfordUpstream.ComplexSupportInjective
