import MumfordUpstream.ComplexLocalizationSupportedReadout
import MumfordUpstream.ComplexRelativeInjectiveConnecting
import MumfordUpstream.FlasqueSectionTruncation

/-! The relative-to-global readout retains the same supported cochain
map as the literal ordinary connecting calculation. -/

namespace MumfordUpstream.ComplexSupportInjective

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open MumfordUpstream.ComplexSingularSupportForget MumfordUpstream.ComplexSingularSupportDerived
open MumfordUpstream.CubicSupportBetti MumfordUpstream.RelativeOpenDeRhamCone
open MumfordUpstream.RelativeSheafRationalComplex MumfordUpstream.FlasqueSectionTruncation
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev B := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf B
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev UC : ModuleCat.{0} ℂ ⥤ B := forget₂ _ _
private abbrev F := UC.mapHomologicalComplex (.up ℕ)
private abbrev e := ComplexShape.embeddingUpNat
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
local instance relativeReadoutSheafDerived (X : TopCat.{0}) : HasDerivedCategory (A X) :=
  HasDerivedCategory.standard _
local instance relativeReadoutGroupDerived : HasDerivedCategory B := HasDerivedCategory.standard _
local instance relativeReadoutGlobalAdditive (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor B n
private abbrev R (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlus
private abbrev G (X : TopCat.{0}) (n : ℤ) := R X ⋙ H n
private abbrev ev (X : TopCat.{0}) := (Γ X).mapHomologicalComplex (.up ℤ)
private abbrev ev₀ (X : TopCat.{0}) := (Γ X).mapHomologicalComplex (.up ℕ)
private abbrev S (X : TopCat.{0}) (U : Opens X) := sheafSectionsSupportedOutside X U
private abbrev W (X : TopCat.{0}) (U : Opens X) := relativeOpenSubspace (U : Set X) (⊤ : Opens X)

variable (X : TopCat.{0}) [MetrizableSpace X] (U : Opens X)

private abbrev Z : CochainComplex.Plus (A X) := ⟨(additiveSingularSupport X U ℂ).extend e,⟨0,inferInstance⟩⟩
private abbrev r := relativeSingularCochains C (TopCat.of (⊤ : Opens X)) (W X U)

theorem relativeSingularSupportedUnit_isIso : IsIso ((Γ X).rightDerivedFunctorPlusUnit.app (Z X U)) := by
  let : (Z X U).obj.IsStrictlyGE 0 := inferInstanceAs (CochainComplex.IsStrictlyGE ((additiveSingularSupport X U ℂ).extend e) 0)
  apply globalUnit_isIso_of_flasque (Z X U) 0
  apply FlasqueExtendNat.TopCat.extendNat_term_isFlasque
  intro n
  exact additiveSingularSupport_flasque X U ℂ n

private theorem additiveSupportSectionReadout (n : ℕ) :
    (additiveSupportSectionComparison X U ℂ n).hom =
      (additiveDerivedSectionsCochainReadout (Γ X) (Z X U) (relativeSingularSupportedUnit_isIso X U) (n:ℤ)).hom ≫
        homologyMap (mapExtendCanonicalIso (Γ X) (additiveSingularSupport X U ℂ) e).hom (n:ℤ) ≫
        (((ev₀ X).obj (additiveSingularSupport X U ℂ)).extendHomologyIso e (j := n) (j' := (n:ℤ)) rfl).hom := by
  let α := (Γ X).rightDerivedFunctorPlusUnit.app (Z X U)
  let a := @asIso _ _ _ _ α (relativeSingularSupportedUnit_isIso X U)
  let h := H (n:ℤ)
  let E₀ := homologyMap (mapExtendCanonicalIso (Γ X) (additiveSingularSupport X U ℂ) e).hom (n:ℤ)
  let E₁ := (((ev₀ X).obj (additiveSingularSupport X U ℂ)).extendHomologyIso e (j := n) (j' := (n:ℤ)) rfl).hom
  let ρ := (additivePlusCochainReadout ((Γ X).mapCochainComplexPlus.obj (Z X U)) (n:ℤ)).hom
  have hh := additiveSupportSectionComparison_unit X U ℂ n
  apply (cancel_epi ((h.mapIso a).hom)).mp
  change h.map α ≫ (additiveSupportSectionComparison X U ℂ n).hom =
    h.map α ≫ ((h.map a.inv ≫ ρ) ≫ E₀ ≫ E₁)
  have h₀ : h.map α ≫ h.map a.inv = 𝟙 _ := (h.mapIso a).hom_inv_id
  simp only [Category.assoc]
  erw [reassoc_of% h₀]
  have hρ : ρ = (DerivedCategory.homologyFunctorFactors B (n:ℤ)).hom.app
      ((Γ X).mapCochainComplexPlus.obj (Z X U)).obj := additivePlusCochainReadout_hom _ _
  exact hh.trans (congrArg (· ≫ E₀ ≫ E₁) hρ.symm)

/-- The module-to-additive cohomology readout of the raw supported map.
This is the left component of the very same relative short-complex map. -/
theorem relativeBetti_readout_ambientSupported (n : ℕ) :
    (relativeBettiToDerivedSingularSupport X U ℂ n).hom ≫
      (additiveDerivedSectionsCochainReadout (Γ X) (Z X U) (relativeSingularSupportedUnit_isIso X U) (n:ℤ)).hom ≫
        homologyMap ((ev X).map (supportedExtendIso X U).inv.hom) (n:ℤ) =
    (complexOrdinaryCohomologyExtendIso (r X U) n).hom ≫
      homologyMap (relativeTopSingularSequenceMap X U).τ₁ (n:ℤ) := by
  let α := ((r X U).sc n).mapHomologyIso UC
  let a := relativeToAdditiveSupport X U ⊤ ℂ
  let s := additiveSupportSectionComparison X U ℂ n
  let d := additiveDerivedSectionsCochainReadout (Γ X) (Z X U) (relativeSingularSupportedUnit_isIso X U) (n:ℤ)
  let p₀ := (ev X).mapIso ((CochainComplex.Plus.ι (A X)).mapIso (supportedExtendIso X U))
  let q₀ := mapExtendCanonicalIso (Γ X) (additiveSingularSupport X U ℂ) e
  let β := ((F.obj (r X U)).extendHomologyIso e (j := n) (j' := (n:ℤ)) rfl)
  let γ := (((ev₀ X).obj (additiveSingularSupport X U ℂ)).extendHomologyIso e (j := n) (j' := (n:ℤ)) rfl)
  let HH := homologyFunctor B (.up ℤ) (n:ℤ)
  let j := HH.mapIso (supportGlobalExtend X U)
  let g := HH.mapIso p₀
  let q := HH.mapIso q₀
  have hj : j.hom = g.hom ≫ q.hom := by
    change HH.map (p₀.hom ≫ q₀.hom) = _
    exact HH.map_comp _ _
  have hτ : (relativeTopSingularSequenceMap X U).τ₁ ≫ (supportGlobalExtend X U).hom = extendMap a e := by
    change (extendMap a e ≫ (supportGlobalExtend X U).inv) ≫ (supportGlobalExtend X U).hom = _
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have hf := congrArg HH.map hτ
  rw [HH.map_comp] at hf
  have hβ : HH.map (extendMap a e) ≫ γ.hom = β.hom ≫ homologyMap a n :=
    extendHomologyIso_hom_naturality a e rfl
  have hs : s.hom = d.hom ≫ q.hom ≫ γ.hom := additiveSupportSectionReadout X U n
  have hL : d.hom ≫ g.inv ≫ j.hom ≫ γ.hom = s.hom := by
    erw [hj]
    simpa only [Category.assoc,Iso.inv_hom_id_assoc] using hs.symm
  have hR : HH.map (relativeTopSingularSequenceMap X U).τ₁ ≫ j.hom ≫ γ.hom =
      β.hom ≫ homologyMap a n := by
    erw [← Category.assoc]
    exact (congrArg (· ≫ γ.hom) hf).trans hβ
  change ((α.inv ≫ homologyMap a n) ≫ s.inv) ≫ d.hom ≫ g.inv =
    (α.inv ≫ β.inv) ≫ HH.map (relativeTopSingularSequenceMap X U).τ₁
  apply (cancel_mono (j.hom ≫ γ.hom)).mp
  simp only [Category.assoc]
  erw [hL,s.inv_hom_id,hR,β.inv_hom_id_assoc]
  exact congrArg (α.inv ≫ ·) (Category.comp_id (homologyMap a n))

#print axioms relativeBetti_readout_ambientSupported

variable [StronglyLocallyContractibleSpace X]

/-- The actual derived relative class reads to the same injective
supported cochain class used in the ordinary connecting. -/
theorem relativeBetti_readout_injectiveSupported (n : ℕ)
    (hI : IsIso ((Γ X).rightDerivedFunctorPlusUnit.app (relativeSupportComplex X U))) :
    (relativeBettiToDerivedSingularSupport X U ℂ n).hom ≫
      (G X (n:ℤ)).map (derivedComplexSingularSupportToInjective X U).hom ≫
        (additiveDerivedSectionsCochainReadout (Γ X) (relativeSupportComplex X U) hI (n:ℤ)).hom =
    (complexOrdinaryCohomologyExtendIso (r X U) n).hom ≫
      homologyMap (relativeTopSingularSequenceMap X U).τ₁ (n:ℤ) ≫
        homologyMap (singularToInjectiveSupportSequenceMap X U).τ₁ (n:ℤ) := by
  let p := (supportedExtendIso X U).inv.hom
  let v := (singularToInjectiveSupportSequenceMap X U).τ₁
  let t := supportedComplexSingularToInjective X U
  let b := relativeTopSingularSequenceMap X U
  let N := homologyFunctor B (.up ℤ) (n:ℤ)
  have ht : ((Γ X).mapCochainComplexPlus.map t).hom = (ev X).map p ≫ v := by
    change (ev X).map (p ≫ _) = (ev X).map p ≫ _
    exact (ev X).map_comp p _
  have h := derivedComplexSingularSupportToInjective_sections X U (n:ℤ)
    (relativeSingularSupportedUnit_isIso X U) hI
  have h' := relativeBetti_readout_ambientSupported X U n
  have hN : homologyMap ((ev X).map p ≫ v) (n:ℤ) =
      homologyMap ((ev X).map p) (n:ℤ) ≫ homologyMap v (n:ℤ) := N.map_comp _ _
  erw [h,ht,hN]
  exact (reassoc_of% h') _

#print axioms relativeBetti_readout_injectiveSupported

end
end MumfordUpstream.ComplexSupportInjective
