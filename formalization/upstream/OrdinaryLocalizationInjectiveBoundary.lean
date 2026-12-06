import MumfordUpstream.OrdinaryLocalizationGlobalReadout
import MumfordUpstream.AdditiveDerivedSectionsConnectingReadout
import MumfordUpstream.ComplexLocalizationTriangle
import OAI.AlgebraicTopology.Support.FlasqueSections

/-! The ordinary localization boundary is the connecting map of the
actual global injective restriction sequence. -/

namespace MumfordUpstream.ComplexSupportInjective

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace
open MumfordUpstream.DerivedCompositeShift MumfordUpstream.CubicSupportBetti
open MumfordUpstream.RelativeOpenDeRhamCone MumfordUpstream.BoundedBelowShortExactTriangle
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3800000

private abbrev B := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf B
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
local instance injectiveBoundarySheafDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance injectiveBoundaryGroupDerived : HasDerivedCategory B := HasDerivedCategory.standard _
local instance injectiveBoundaryGlobalAdditive (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
local instance injectiveBoundaryMappedAdditive (X : TopCat.{0}) :
    (Γ X).mapCochainComplexPlus.Additive := by
  constructor
  intro Y Z f g
  apply (CochainComplex.Plus.ι B).map_injective
  apply HomologicalComplex.Hom.ext
  funext n
  apply (Γ X).map_add
local instance injectiveBoundaryMappedZero (X : TopCat.{0}) :
    (Γ X).mapCochainComplexPlus.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive _
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor B n
private abbrev R (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlus
private abbrev G (X : TopCat.{0}) (n : ℤ) := R X ⋙ H n
private abbrev S := ordinaryLocalizationCochainSequence
local instance injectiveBoundaryDerivedShift (X : TopCat.{0}) : (R X).CommShift ℤ := standardRightDerivedCommShift (Γ X)

variable (X : TopCat.{0}) (U : Opens X)

private theorem injectiveTerms_flasque (n : ℤ) : ((complexConstantInjectiveComplex X).X n).IsFlasque := by
  letI : Injective ((complexConstantInjectiveComplex X).X n) := complexConstantInjectiveComplex_injective X n
  exact InjectiveFlasque.TopCat.injective_isFlasque X _

theorem ordinaryLocalizationSupportedSectionsUnit_isIso :
    IsIso ((Γ X).rightDerivedFunctorPlusUnit.app (S X U).X₁) := by
  let K := (S X U).X₁
  letI : K.obj.IsStrictlyGE 0 := by
    change CochainComplex.IsStrictlyGE (((sheafSectionsSupportedOutside X U).mapHomologicalComplex (.up ℤ)).obj
      (complexConstantInjectiveComplex X)) 0
    infer_instance
  apply globalUnit_isIso_of_flasque K 0
  intro n
  letI := injectiveTerms_flasque X n
  change ((sheafSectionsSupportedOutside X U).obj ((complexConstantInjectiveComplex X).X n)).IsFlasque
  infer_instance

theorem ordinaryLocalizationGlobalCochainSequence_shortExact :
    (((S X U).map ((Γ X).mapCochainComplexPlus)).map (CochainComplex.Plus.ι B)).ShortExact :=
  FlasqueComparison.TopCat.Sheaf.supportRestrictionSectionsComplexShortComplex_shortExact_of_flasque
    X U ⊤ (complexConstantInjectiveComplex X) (injectiveTerms_flasque X)

/-- Once sections of the open injective model are read by their actual
sections unit, ordinary localization acts by the native cochain boundary. -/
theorem ordinaryLocalizationBoundary_globalSections
    (ho : IsIso ((Γ X).rightDerivedFunctorPlusUnit.app (S X U).X₃)) :
    (G X 5).map (ordinaryLocalizationTriangle X U).mor₂ ≫
      (ordinaryLocalizationGlobalShiftIso X U 5).hom ≫
      (additiveDerivedSectionsCochainReadout (Γ X) (S X U).X₁
        (ordinaryLocalizationSupportedSectionsUnit_isIso X U) 6).hom =
    (G X 5).map (additiveLocalizationArrowIso X U).inv.right ≫
      (additiveDerivedSectionsCochainReadout (Γ X) (S X U).X₃ ho 5).hom ≫
      (ordinaryLocalizationGlobalCochainSequence_shortExact X U).δ 5 6 rfl := by
  let n : ℤ := 5
  let hS := ordinaryLocalizationCochainSequence_shortExact X U
  let hT := ordinaryLocalizationGlobalCochainSequence_shortExact X U
  let T := triangle (S X U) hS
  let a := (additiveLocalizationArrowIso X U).inv.right
  let t := (R X).map T.mor₃ ≫ ((R X).commShiftIso (1 : ℤ)).hom.app T.obj₁
  have h := additiveDerivedSectionsConnecting_readout (Γ X) (S X U) hS hT
    (ordinaryLocalizationSupportedSectionsUnit_isIso X U) ho n
  let s := ordinaryLocalizationGlobalShiftIso X U n
  have he : s.hom = (H n).map (((R X).commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫
      ((H 0).shiftIso (1 : ℤ) n (1+n) rfl).hom.app ((R X).obj T.obj₁) := rfl
  rw [ordinaryLocalizationTriangle_mor₂]
  change (G X n).map (a ≫ T.mor₃) ≫ s.hom ≫ _ = _
  erw [he]
  have hF : (G X n).map (a ≫ T.mor₃) = (G X n).map a ≫ (H n).map ((R X).map T.mor₃) :=
    (G X n).map_comp a T.mor₃
  erw [hF]
  simp only [Category.assoc]
  have ht : (H n).map ((R X).map T.mor₃) ≫ (H n).map
      (((R X).commShiftIso (1 : ℤ)).hom.app T.obj₁) = (H n).map t :=
    ((H n).map_comp _ _).symm
  erw [reassoc_of% ht]
  erw [← Category.assoc ((H n).map t)]
  change (G X n).map a ≫ (H 0).shiftMap t n (1+n) rfl ≫ _ = _
  erw [h]
  rfl

#print axioms ordinaryLocalizationBoundary_globalSections

end
end MumfordUpstream.ComplexSupportInjective
