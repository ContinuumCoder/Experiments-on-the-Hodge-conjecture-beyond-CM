import MumfordUpstream.OrdinaryLocalizationGlobalReadout
import MumfordUpstream.AdditiveCochainReadoutNaturality

/-! The supported comparison in the ordinary localization triangle is
the map of sections of the explicit comparison of constant resolutions. -/

namespace MumfordUpstream.ComplexSupportInjective

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open MumfordUpstream.ComplexSingularSupportDerived MumfordUpstream.ComplexSingularSupportForget
open MumfordUpstream.CubicSupportBetti MumfordUpstream.RelativeOpenDeRhamCone
open MumfordUpstream.RelativeSheafRationalComplex
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

private abbrev B := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf B
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
local instance supportedSectionsSheafDerived (X : TopCat.{0}) : HasDerivedCategory (A X) :=
  HasDerivedCategory.standard _
local instance supportedSectionsGroupDerived : HasDerivedCategory B := HasDerivedCategory.standard _
local instance supportedSectionsGlobalAdditive (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor B n
private abbrev R (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlus
private abbrev G (X : TopCat.{0}) (n : ℤ) := R X ⋙ H n
private abbrev F (X : TopCat.{0}) (U : Opens X) := sheafSectionsSupportedOutside X U
private abbrev E := ComplexShape.embeddingUpNat

variable (X : TopCat.{0}) [StronglyLocallyContractibleSpace X] [MetrizableSpace X] (U : Opens X)

private abbrev K := ((sheafForget X).mapHomologicalComplex (.up ℕ)).obj (SheafResolution.singularSheafComplex X)
private abbrev W : CochainComplex.Plus (A X) := ⟨(K X).extend E,⟨0,inferInstance⟩⟩
private abbrev Z : CochainComplex.Plus (A X) := ⟨(additiveSingularSupport X U ℂ).extend E,⟨0,inferInstance⟩⟩
private abbrev I : CochainComplex.Plus (A X) :=
  ⟨complexConstantInjectiveComplex X,⟨0,complexConstantInjectiveComplex_isStrictlyGE X⟩⟩

/-- Commuting ordinary support with extension to integer cochains. -/
def supportedExtendIso : (F X U).mapCochainComplexPlus.obj (W X) ≅ Z X U :=
  (CochainComplex.Plus.fullyFaithfulι (A X)).preimageIso
    (mapExtendCanonicalIso (F X U) (K X) E)

/-- The explicit supported cochain map before deriving global sections. -/
def supportedComplexSingularToInjective : Z X U ⟶ relativeSupportComplex X U :=
  (supportedExtendIso X U).inv ≫ (F X U).mapCochainComplexPlus.map (⟨complexSingularToInjective X⟩ : W X ⟶ I X)

theorem derivedComplexSingularSupportToInjective_hom_eq :
    (derivedComplexSingularSupportToInjective X U).hom = (Q X).map (supportedComplexSingularToInjective X U) := by
  change (Q X).map (supportedExtendIso X U).inv ≫ (complexSingularSupportDerivedIso X U).hom = _
  erw [complexSingularSupportDerivedIso_hom_eq]
  exact ((Q X).map_comp (supportedExtendIso X U).inv
    ((F X U).mapCochainComplexPlus.map (⟨complexSingularToInjective X⟩ : W X ⟶ I X))).symm

theorem derivedComplexSingularSupportToInjective_sections (n : ℤ)
    (hZ : IsIso ((Γ X).rightDerivedFunctorPlusUnit.app (Z X U)))
    (hI : IsIso ((Γ X).rightDerivedFunctorPlusUnit.app (relativeSupportComplex X U))) :
    (G X n).map (derivedComplexSingularSupportToInjective X U).hom ≫
        (additiveDerivedSectionsCochainReadout (Γ X) (relativeSupportComplex X U) hI n).hom =
      (additiveDerivedSectionsCochainReadout (Γ X) (Z X U) hZ n).hom ≫
        homologyMap ((Γ X).mapCochainComplexPlus.map (supportedComplexSingularToInjective X U)).hom n := by
  rw [derivedComplexSingularSupportToInjective_hom_eq]
  exact additiveDerivedSectionsCochainReadout_naturality (Γ X) (supportedComplexSingularToInjective X U) hZ hI n

#print axioms derivedComplexSingularSupportToInjective_hom_eq
#print axioms derivedComplexSingularSupportToInjective_sections

end
end MumfordUpstream.ComplexSupportInjective
