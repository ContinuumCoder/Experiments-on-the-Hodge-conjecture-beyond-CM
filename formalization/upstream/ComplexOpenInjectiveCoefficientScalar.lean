import MumfordUpstream.ComplexInjectiveCoefficientScalar
import MumfordUpstream.SupportedDerivedRestriction
import MumfordUpstream.ComplexDerivedConstantHomeomorphismScalar

/-! The independently resolved ordinary open uses the same coefficient
scalar as the restriction of the actual ambient resolution. -/

namespace MumfordUpstream.ComplexSupportInjective

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open MumfordUpstream.SupportedDerivedRestriction
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.Algebra.Homology.MapExtendNaturality.HomologicalComplex
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.SheafCohomology.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev B := AddCommGrpCat.of ℂ
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev V {X : TopCat.{0}} (U : Opens X) := (Opens.toTopCat X).obj U
private abbrev e := ComplexShape.embeddingUpNat
private abbrev I (X : TopCat.{0}) :=
  OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X B
private abbrev I₀ (X : TopCat.{0}) : CochainComplex.Plus (A X) :=
  ⟨complexConstantInjectiveComplex X,⟨0,inferInstance⟩⟩
private abbrev P {X : TopCat.{0}} (U : Opens X) := complexSupportPushforward U.inclusion'
private abbrev F {X : TopCat.{0}} (U : Opens X) := U.isOpenEmbedding.sheafPullback Ab
private abbrev iS {X : TopCat.{0}} (U : Opens X) := OpenRestriction.TopCat.constantOpenSheafRestrictionIso X U B

local instance openScalarDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance openScalarPushAdd {X : TopCat.{0}} (U : Opens X) : (P U).Additive :=
  complexSupportPushforward_additive U.inclusion'
local instance openScalarRestrictAdd {X : TopCat.{0}} (U : Opens X) : (openRestrictionPushforward X U).Additive :=
  ⟨by intros; rfl⟩

private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev R {X : TopCat.{0}} (U : Opens X) := (P U).rightDerivedFunctorPlus
private abbrev G {X : TopCat.{0}} (U : Opens X) := (P U).mapCochainComplexPlus
private abbrev η {X : TopCat.{0}} (U : Opens X) := (P U).rightDerivedFunctorPlusUnit

private theorem adjoint_scalar {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {G : D ⥤ C}
    (k : F ⊣ G) {X : C} {Y : D} (f : X ⟶ G.obj Y) (a : X ⟶ X) (b : Y ⟶ Y)
    (h : a ≫ f = f ≫ G.map b) :
    F.map a ≫ (k.homEquiv X Y).symm f = (k.homEquiv X Y).symm f ≫ b := by
  apply (k.homEquiv X Y).injective
  rw [k.homEquiv_naturality_left,k.homEquiv_naturality_right]
  simpa only [Equiv.apply_symm_apply] using h

private theorem inverse_scalar {C : Type*} [Category C] {X Y : C}
    (t : X ≅ Y) (a : X ⟶ X) (b : Y ⟶ Y) (h : a ≫ t.hom = t.hom ≫ b) :
    b ≫ t.inv = t.inv ≫ a := by
  apply (cancel_epi t.hom).mp
  rw [← Category.assoc,← h,Category.assoc,t.hom_inv_id,Category.comp_id,t.hom_inv_id_assoc]

private theorem openConstantIso_scalar {X : TopCat.{0}} (U : Opens X) (a : ℂ) :
    complexConstantSheafScalar (V U) a ≫ (iS U).hom =
      (iS U).hom ≫ (F U).map (complexConstantSheafScalar X a) := by
  let j := U.inclusion'
  let h := OpenRestriction.TopCat.openSheafRestrictionAdjunction X U
  let c := constantRestriction j B
  let x := complexConstantSheafScalar X a
  let y := complexConstantSheafScalar (V U) a
  let t := iS U
  have hc : x ≫ c = c ≫ (P U).map y :=
    constantRestriction_natural_map j ((forget₂ (ModuleCat.{0} ℂ) Ab).map (a • 𝟙 (ModuleCat.of ℂ ℂ)))
  have ht : (F U).map x ≫ t.inv = t.inv ≫ y := adjoint_scalar h c x y hc
  exact inverse_scalar t.symm ((F U).map x) y ht

private abbrev K {X : TopCat.{0}} (U : Opens X) :=
  OpenInjectiveTo.TopCat.restrictedAmbientConstantResolution X U B
private abbrev aug {X : TopCat.{0}} (U : Opens X) :=
  OpenInjectiveTo.TopCat.restrictedAmbientConstantAugmentation X U B
private abbrev cmp {X : TopCat.{0}} (U : Opens X) :=
  OpenInjectiveTo.TopCat.restrictedAmbientToOpenResolution X U B
private abbrev uNat {X : TopCat.{0}} (U : Opens X) (a : ℂ) :=
  ((F U).mapHomologicalComplex (.up ℕ)).map (complexResolutionScalar X a)

private theorem scalar_chain {C : Type*} [Category C] {A B D E : C}
    (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E) (a : A ⟶ A) (b : B ⟶ B) (d : D ⟶ D) (e : E ⟶ E)
    (hf : a ≫ f = f ≫ b) (hg : b ≫ g = g ≫ d) (hh : d ≫ h = h ≫ e) :
    (f ≫ g ≫ h) ≫ e = a ≫ f ≫ g ≫ h := by
  simp only [Category.assoc]
  rw [← hh,← Category.assoc g,← hg,Category.assoc b,← Category.assoc f,← hf,Category.assoc]

private theorem restrictedAugmentation_scalar {X : TopCat.{0}} (U : Opens X) (a : ℂ) :
    aug U ≫ uNat U a = complexStandardConstantScalar (V U) a ≫ aug U := by
  let K₀ := (F U).mapHomologicalComplex (.up ℕ)
  let r := (singleMapHomologicalComplex (F U) (.up ℕ) 0).inv
  let F₀ := CochainComplex.single₀ (A (V U))
  let c := complexConstantSheafScalar X a
  let d := complexConstantSheafScalar (V U) a
  let m := (iS U).hom
  let j := r.app (complexSupportConstant X)
  let b := K₀.map (I X).ι
  let u := K₀.map (complexStandardConstantScalar X a)
  let v := K₀.map (complexResolutionScalar X a)
  have hn : F₀.map ((F U).map c) ≫ r.app (complexSupportConstant X) =
      r.app (complexSupportConstant X) ≫ K₀.map (complexStandardConstantScalar X a) := r.naturality c
  have hc : d ≫ m = m ≫ (F U).map c := openConstantIso_scalar U a
  have hm : F₀.map d ≫ F₀.map m = F₀.map m ≫ F₀.map ((F U).map c) :=
    (F₀.map_comp d m).symm.trans ((congrArg F₀.map hc).trans (F₀.map_comp _ _))
  have hb : u ≫ b = b ≫ v :=
    (K₀.map_comp _ _).symm.trans
      ((congrArg K₀.map (constantAugmentationNat_complexResolutionScalar X a).symm).trans (K₀.map_comp _ _))
  exact scalar_chain (F₀.map m) j b (F₀.map d) (F₀.map ((F U).map c)) u v hm hn hb

private abbrev bounded {X : TopCat.{0}} (L : CochainComplex (A X) ℕ) :
    CochainComplex.Plus (A X) := ⟨L.extend e,⟨0,inferInstance⟩⟩

private abbrev morphism {X : TopCat.{0}} {L M : CochainComplex (A X) ℕ} (f : L ⟶ M) :
    bounded L ⟶ bounded M := ⟨extendMap f e⟩

private theorem scalar_comparison_from_augmentations {C : Type*} [Category C] {A B D : C}
    (u : A ⟶ B) [IsIso u] (c : B ⟶ D) (x : A ⟶ A) (y : B ⟶ B) (z : D ⟶ D)
    (h₁ : u ≫ y = x ≫ u) (h₂ : (u ≫ c) ≫ z = x ≫ u ≫ c) : y ≫ c = c ≫ z := by
  apply (cancel_epi u).mp
  rw [← Category.assoc u y,h₁,Category.assoc,← h₂,Category.assoc]

private theorem openInjectiveComparison_scalar {X : TopCat.{0}} (U : Opens X) (a : ℂ) :
    (Q (V U)).map (morphism (uNat U a)) ≫ (Q (V U)).map (morphism (cmp U)) =
      (Q (V U)).map (morphism (cmp U)) ≫
        (Q (V U)).map (morphism (complexResolutionScalar (V U) a)) := by
  let q := Q (V U)
  let au := aug U
  let cp := cmp U
  let z := complexStandardConstantScalar (V U) a
  let au' := (I (V U)).ι
  let v := uNat U a
  let w := complexResolutionScalar (V U) a
  let F {L M : CochainComplex (A (V U)) ℕ} (x : L ⟶ M) := q.map (morphism x)
  have h₀ : au ≫ cp = au' := OpenInjectiveTo.TopCat.restrictedAmbientAugmentation_comp_comparison X U B
  have hf {L M N : CochainComplex (A (V U)) ℕ} (g : L ⟶ M) (h : M ⟶ N) :
      F (g ≫ h) = F g ≫ F h := by
    change q.map (morphism (g ≫ h)) = q.map (morphism g) ≫ q.map (morphism h)
    rw [← q.map_comp]
    exact congrArg q.map ((CochainComplex.Plus.ι (A (V U))).map_injective (extendMap_comp g h e))
  let : IsIso (F au) := Localization.inverts q (CochainComplex.Plus.quasiIso _) _
    ((quasiIso_extendMap_iff au e).mpr (OpenInjectiveTo.TopCat.restrictedAmbientConstantAugmentation_quasiIso X U B))
  have h₁ : F au ≫ F v = F z ≫ F au :=
    (hf au v).symm.trans ((congrArg (fun x => F x) (restrictedAugmentation_scalar U a)).trans (hf z au))
  have ha : F au ≫ F cp = F au' := (hf au cp).symm.trans (congrArg (fun x => F x) h₀)
  have hb : F au' ≫ F w = F z ≫ F au' := (hf au' w).symm.trans
    ((congrArg (fun x => F x) (constantAugmentationNat_complexResolutionScalar (V U) a)).trans (hf z au'))
  have h₂ : (F au ≫ F cp) ≫ F w = F z ≫ F au ≫ F cp :=
    (congrArg (· ≫ F w) ha).trans (hb.trans (congrArg (F z ≫ ·) ha.symm))
  exact scalar_comparison_from_augmentations (F au) (F cp) (F z) (F v) (F w) h₁ h₂

#print axioms openInjectiveComparison_scalar

private abbrev H {X : TopCat.{0}} (U : Opens X) := openRestrictionPushforward X U
private abbrev D {X : TopCat.{0}} (U : Opens X) := (H U).mapCochainComplexPlus.obj (I₀ X)

/-- Multiplication on the direct image of the restricted ambient
injective complex in the localization sequence. -/
def openRestrictionInjectiveScalar {X : TopCat.{0}} (U : Opens X) (a : ℂ) : D U ⟶ D U :=
  ⟨((H U).mapHomologicalComplex (.up ℤ)).map (complexInjectiveScalar X a)⟩

private abbrev ambientExtendIso {X : TopCat.{0}} (U : Opens X) :=
  mapExtendCanonicalIso (H U) (I X).cocomplex e
private abbrev openExtendIso {X : TopCat.{0}} (U : Opens X) :=
  mapExtendCanonicalIso (P U) (K U) e

private def ambientRestrictionExtensionIso {X : TopCat.{0}} (U : Opens X) :
    D U ≅ (G U).obj (bounded (K U)) :=
  (CochainComplex.Plus.fullyFaithfulι (A X)).preimageIso
    (ambientExtendIso U ≪≫ (openExtendIso U).symm)

private theorem ambientRestrictionExtension_comp {X : TopCat.{0}} (U : Opens X) :
    (show D U ⟶ (G U).obj (I₀ (V U)) from ⟨ambientRestrictionDirectImageComparison X U⟩) =
      (ambientRestrictionExtensionIso U).hom ≫ (G U).map (morphism (cmp U)) := by
  apply (CochainComplex.Plus.ι (A X)).map_injective
  change (ambientExtendIso U).hom ≫ ((openExtendIso U).inv ≫
    ((P U).mapHomologicalComplex (.up ℤ)).map (extendMap (cmp U) e)) =
    ((ambientExtendIso U).hom ≫ (openExtendIso U).inv) ≫
    ((P U).mapHomologicalComplex (.up ℤ)).map (extendMap (cmp U) e)
  exact (Category.assoc _ _ _).symm

private theorem ambientRestrictionExtension_scalar {X : TopCat.{0}} (U : Opens X) (a : ℂ) :
    openRestrictionInjectiveScalar U a ≫ (ambientRestrictionExtensionIso U).hom =
      (ambientRestrictionExtensionIso U).hom ≫ (G U).map (morphism (uNat U a)) := by
  apply (CochainComplex.Plus.ι (A X)).map_injective
  let h := ambientExtendIso U
  let o := openExtendIso U
  let s := complexResolutionScalar X a
  let Pz := (P U).mapHomologicalComplex (.up ℤ)
  let Hz := (H U).mapHomologicalComplex (.up ℤ)
  let Hn := (H U).mapHomologicalComplex (.up ℕ)
  let r := uNat U a
  have h₁ : Hz.map (extendMap s e) ≫ h.hom = h.hom ≫ extendMap (Hn.map s) e :=
    mapExtendCanonicalIso_naturality (H U) (I X).cocomplex e s
  have h₂ : extendMap (Hn.map s) e ≫ o.inv = o.inv ≫ Pz.map (extendMap r e) :=
    mapExtendCanonicalIso_inv_naturality (P U) r e
  change Hz.map (extendMap s e) ≫ (h.hom ≫ o.inv) =
    (h.hom ≫ o.inv) ≫ Pz.map (extendMap r e)
  rw [← Category.assoc,h₁,Category.assoc,h₂,Category.assoc]

private theorem openInjectiveComparison_scalar_afterUnit {X : TopCat.{0}} (U : Opens X) (a : ℂ) :
    (Q X).map ((G U).map (morphism (uNat U a))) ≫
      (Q X).map ((G U).map (morphism (cmp U))) ≫ (η U).app (I₀ (V U)) =
    (Q X).map ((G U).map (morphism (cmp U))) ≫ (η U).app (I₀ (V U)) ≫
      (R U).map ((Q (V U)).map (morphism (complexResolutionScalar (V U) a))) := by
  let r := R U
  let p := G U
  let q := Q X
  let q₀ := Q (V U)
  let unit := η U
  let L := bounded (K U)
  let M := I₀ (V U)
  let v := morphism (uNat U a)
  let b := morphism (cmp U)
  let w := morphism (complexResolutionScalar (V U) a)
  have hv : q.map (p.map v) ≫ unit.app L = unit.app L ≫ r.map (q₀.map v) := unit.naturality v
  have hb : q.map (p.map b) ≫ unit.app M = unit.app L ≫ r.map (q₀.map b) := unit.naturality b
  have h : r.map (q₀.map v) ≫ r.map (q₀.map b) = r.map (q₀.map b) ≫ r.map (q₀.map w) := by
    rw [← r.map_comp,← r.map_comp,openInjectiveComparison_scalar U a]
  change q.map (p.map v) ≫ q.map (p.map b) ≫ unit.app M =
    q.map (p.map b) ≫ unit.app M ≫ r.map (q₀.map w)
  rw [hb,← Category.assoc,hv,Category.assoc,h,← Category.assoc,← hb,Category.assoc]

/-- The right comparison with the ordinary open term preserves the
scalar on its actual additive constant coefficients. -/
theorem additiveLocalizationArrowIso_right_scalar {X : TopCat.{0}} (U : Opens X) (a : ℂ) :
    (Q X).map (openRestrictionInjectiveScalar U a) ≫ (additiveLocalizationArrowIso X U).hom.right =
      (additiveLocalizationArrowIso X U).hom.right ≫ (R U).map (complexAdditiveConstantDerivedScalar (V U) a) := by
  let q := Q X
  let q₀ := Q (V U)
  let r := R U
  let p := G U
  let unit := η U
  let M := I₀ (V U)
  let u := openRestrictionInjectiveScalar U a
  let v := morphism (uNat U a)
  let cp := morphism (cmp U)
  let w := morphism (complexResolutionScalar (V U) a)
  let j := morphism (I (V U)).ι
  let σ := complexAdditiveConstantDerivedScalar (V U) a
  let c := ambientRestrictionExtensionIso U
  let b := (show D U ⟶ p.obj M from ⟨ambientRestrictionDirectImageComparison X U⟩)
  let : IsIso (q₀.map j) := Localization.inverts q₀ (CochainComplex.Plus.quasiIso _) j
    ((quasiIso_extendMap_iff (I (V U)).ι e).mpr (I (V U)).quasiIso)
  let α := asIso (q₀.map j)
  have h₀ : (additiveLocalizationArrowIso X U).hom.right = q.map b ≫ unit.app M ≫ r.map α.inv :=
    additiveLocalizationArrowIso_right_factor X U
  have h₁ : q.map u ≫ q.map c.hom = q.map c.hom ≫ q.map (p.map v) := by
    rw [← q.map_comp, ← q.map_comp,ambientRestrictionExtension_scalar U a]
  have h₂ : q.map b = q.map c.hom ≫ q.map (p.map cp) :=
    (congrArg q.map (ambientRestrictionExtension_comp U)).trans (q.map_comp _ _)
  have h₃ : α.hom ≫ q₀.map w = σ ≫ α.hom := by
    change q₀.map j ≫ q₀.map w = q₀.map (morphism (complexStandardConstantScalar (V U) a)) ≫ q₀.map j
    rw [← q₀.map_comp, ← q₀.map_comp]
    apply congrArg q₀.map
    apply (CochainComplex.Plus.ι (A (V U))).map_injective
    exact constantAugmentation_complexInjectiveScalar (V U) a
  have h₄ : q₀.map w ≫ α.inv = α.inv ≫ σ := inverse_scalar α σ (q₀.map w) h₃.symm
  have h₅ : r.map (q₀.map w) ≫ r.map α.inv = r.map α.inv ≫ r.map σ := by
    rw [← r.map_comp,← r.map_comp,h₄]
  have h₆ : q.map (p.map v) ≫ q.map (p.map cp) ≫ unit.app M =
      q.map (p.map cp) ≫ unit.app M ≫ r.map (q₀.map w) := openInjectiveComparison_scalar_afterUnit U a
  rw [h₀,h₂]
  simp only [Category.assoc]
  rw [← Category.assoc (q.map u),h₁]
  simp only [Category.assoc]
  rw [← Category.assoc (q.map (p.map cp)),← Category.assoc (q.map (p.map v)), h₆]
  simp only [Category.assoc,h₅]
  rfl

#print axioms additiveLocalizationArrowIso_right_scalar

end
end MumfordUpstream.ComplexSupportInjective
