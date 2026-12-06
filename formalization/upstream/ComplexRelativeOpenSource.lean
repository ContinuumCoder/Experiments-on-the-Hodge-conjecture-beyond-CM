import MumfordUpstream.ComplexRelativeSingularSequence
import MumfordUpstream.ComplexOpenSingularBetti
import MumfordUpstream.ComplexLocalizationRawSource
import MumfordUpstream.ComplexRelativeInjectiveConnecting
import MumfordUpstream.AdditiveCochainReadoutNaturality

/-! The complement component uses the same absolute open cochain
comparison as the ordinary Betti readout. -/

namespace MumfordUpstream.ComplexSupportInjective

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open MumfordUpstream.ComplexOpenSingularBetti MumfordUpstream.ComplexSingularSupportDerived
open MumfordUpstream.ComplexLocalizationAbsoluteSource MumfordUpstream.ComplexLocalizationRawSource
open MumfordUpstream.FlasqueSectionTruncation MumfordUpstream.RelativeBettiDerivedOpenRestriction
open MumfordUpstream.RelativeOpenDeRhamCone MumfordUpstream.CubicSupportBetti
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev B := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf B
private abbrev UC := forget₂ (ModuleCat.{0} ℂ) B
private abbrev F := UC.mapHomologicalComplex (.up ℕ)
private abbrev e := ComplexShape.embeddingUpNat
private abbrev top (X : TopCat.{0}) : Opens X := ⊤
private abbrev W (X : TopCat.{0}) (U : Opens X) := relativeOpenSubspace (U : Set X) (top X)
private abbrev Y (X : TopCat.{0}) (U : Opens X) := (Opens.toTopCat X).obj U
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
local instance relativeOpenBoundedDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance relativeOpenGroupDerived : HasDerivedCategory B := HasDerivedCategory.standard _
local instance relativeOpenGlobalAdditive (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
private abbrev H := DerivedCategory.Plus.homologyFunctor B
private abbrev G (X : TopCat.{0}) (n : ℤ) := (Γ X).rightDerivedFunctorPlus ⋙ H n
private abbrev R (X : TopCat.{0}) (U : Opens X) := openRestrictionPushforward X U
private abbrev J (X : TopCat.{0}) (U : Opens X) := restrictedAmbientOpenComplex X U

/-- The inclusion from the chosen open into its equivalent nested
presentation inside the top open. -/
def relativeTopComplementMap (X : TopCat.{0}) (U : Opens X) : Y X U ⟶ TopCat.of (W X U) :=
  eqToHom (congrArg (fun V : Opens X => TopCat.of V) (top_inf_eq U).symm) ≫
    (TopCat.isoOfHomeo (relativeOpenIntersectionHomeomorph X U (top X))).inv

/-- The right component is literal flattening of the nested relative
complement, followed by the standard absolute cochain map for the open. -/
theorem relativeTopSingularSequenceMap_τ₃_open (X : TopCat.{0}) (U : Opens X) :
    let P := Functor.singularCochainsFunctor C
    let i := (eqToHom (congrArg (fun V : Opens X => TopCat.of V) (top_inf_eq U).symm)).op
    (relativeTopSingularSequenceMap X U).τ₃ =
      extendMap (F.map ((relativeOpenIntersectionCochainsIso X C U (top X)).hom ≫ P.map i)) e ≫
        complexOpenCochainReadout X U ≫
        ((NatIso.mapHomologicalComplex (openRestrictedGlobalSectionsIso X U) (.up ℤ)).app
          (complexSingularAbsoluteComplex X).obj).inv := rfl

#print axioms relativeTopSingularSequenceMap_τ₃_open

variable (X : TopCat.{0}) [MetrizableSpace X] [StronglyLocallyContractibleSpace X] (U : Opens X)
  [LocallyPathConnectedSpace (Y X U)] [StronglyLocallyContractibleSpace (Y X U)] [MetrizableSpace (Y X U)]

private theorem relativeOpenBound : (J X U).obj.IsStrictlyGE 0 := by
  change CochainComplex.IsStrictlyGE (((R X U).mapHomologicalComplex (.up ℤ)).obj (complexConstantInjectiveComplex X)) 0
  infer_instance

theorem relativeOpenSectionsUnit_isIso : IsIso ((Γ X).rightDerivedFunctorPlusUnit.app (J X U)) := by
  let : (J X U).obj.IsStrictlyGE 0 := relativeOpenBound X U
  exact globalUnit_isIso_of_flasque (J X U) 0 (restrictedAmbientOpenComplex_flasque X U)

private theorem relativeOpenSectionsComparison (n : ℤ) :
    (additiveDerivedSectionsCochainReadout (Γ X) (J X U) (relativeOpenSectionsUnit_isIso X U) n).hom =
      (@sectionComparison X (J X U) n 0 (relativeOpenBound X U) (restrictedAmbientOpenComplex_flasque X U)).hom := by
  let h := H n
  let u := (Γ X).rightDerivedFunctorPlusUnit.app (J X U)
  let a := @asIso _ _ _ _ u (relativeOpenSectionsUnit_isIso X U)
  change h.map a.inv ≫ (additivePlusCochainReadout ((Γ X).mapCochainComplexPlus.obj (J X U)) n).hom =
    h.map a.inv ≫ (DerivedCategory.homologyFunctorFactors B n).hom.app ((Γ X).mapCochainComplexPlus.obj (J X U)).obj
  exact congrArg (h.map a.inv ≫ ·) (additivePlusCochainReadout_hom _ _)

/-- The raw relative complement class in the ordinary derived localization. -/
def complexRelativeComplementDerivedReadout (n : ℕ) :=
  UC.map (Functor.singularCohomologyPullback C (relativeTopComplementMap X U) n) ≫
    UC.map (Functor.singularCohomologyPullback C (Opens.inclusionTopIso (Y X U)).hom n) ≫
      (complexBettiToLocalizationOpen X U n).hom

theorem complexRelativeComplementDerivedReadout_cochain (n : ℕ) :
    complexRelativeComplementDerivedReadout X U n ≫
      (G X (n:ℤ)).map (additiveLocalizationArrowIso X U).inv.right ≫
      (additiveDerivedSectionsCochainReadout (Γ X) (J X U) (relativeOpenSectionsUnit_isIso X U) (n:ℤ)).hom =
    (complexOrdinaryCohomologyExtendIso (Basic.singularCochains C (TopCat.of (W X U))) n).hom ≫
      homologyMap (relativeTopSingularSequenceMap X U).τ₃ (n:ℤ) ≫
        homologyMap (singularToInjectiveSupportSequenceMap X U).τ₃ (n:ℤ) := by
  let y := Y X U
  let g := relativeTopComplementMap X U
  let d := homologyMap (extendMap (F.map (Functor.singularPullback C g)) e) (n:ℤ)
  let p := UC.map (Functor.singularCohomologyPullback C g n)
  let i := UC.map (Functor.singularCohomologyPullback C (Opens.inclusionTopIso y).hom n)
  let B₀ := (complexBettiToLocalizationOpen X U n).hom
  let t := (G X (n:ℤ)).map (additiveLocalizationArrowIso X U).inv.right
  let β := (complexSingularExtendCohomologyIso y n).hom
  let α := (complexSingularExtendCohomologyIso (TopCat.of (W X U)) n).hom
  let c := homologyMap (complexOpenCochainReadout X U) (n:ℤ)
  let a := (NatIso.mapHomologicalComplex (openRestrictedGlobalSectionsIso X U) (.up ℤ)).app
    (complexSingularAbsoluteComplex X).obj
  let v := homologyMap a.inv (n:ℤ)
  let f := (singularToInjectiveSupportSequenceMap X U).τ₃
  let h := homologyMap f (n:ℤ)
  let k := homologyMap (relativeTopSingularSequenceMap X U).τ₃ (n:ℤ)
  let m := (additiveDerivedSectionsCochainReadout (Γ X) (J X U) (relativeOpenSectionsUnit_isIso X U) (n:ℤ)).hom
  let s := (@sectionComparison X (J X U) (n:ℤ) 0 (relativeOpenBound X U) (restrictedAmbientOpenComplex_flasque X U)).hom
  have h₀ : i ≫ B₀ ≫ t ≫ s = β ≫ c ≫ v ≫ h := complexBettiToLocalizationOpen_raw X U n
  have h₁ : p ≫ β = α ≫ d := complexSingularExtendCohomologyIso_natural g n
  have h₂ : k = d ≫ c ≫ v := by
    let P := Functor.singularCochainsFunctor C
    let z := (eqToHom (congrArg (fun V : Opens X => TopCat.of V) (top_inf_eq U).symm)).op
    have hq : (relativeOpenIntersectionCochainsIso X C U (top X)).hom ≫ P.map z = Functor.singularPullback C g :=
      (P.map_comp _ _).symm
    have h₃ : (relativeTopSingularSequenceMap X U).τ₃ =
        extendMap (F.map (Functor.singularPullback C g)) e ≫ complexOpenCochainReadout X U ≫ a.inv :=
      (relativeTopSingularSequenceMap_τ₃_open X U).trans
        (congrArg (fun q => extendMap (F.map q) e ≫ complexOpenCochainReadout X U ≫ a.inv) hq)
    refine (congrArg (fun q => homologyMap q (n:ℤ)) h₃).trans ?_
    exact HomologicalComplex.homologyMap_comp _ _ _ |>.trans
      (congrArg (d ≫ ·) (HomologicalComplex.homologyMap_comp _ _ _))
  have hm : m = s := relativeOpenSectionsComparison X U (n:ℤ)
  change (p ≫ i ≫ B₀) ≫ t ≫ m = α ≫ k ≫ h
  rw [hm,h₂]
  calc
    (p ≫ i ≫ B₀) ≫ t ≫ s = p ≫ (i ≫ B₀ ≫ t ≫ s) := by simp only [Category.assoc]
    _ = p ≫ (β ≫ c ≫ v ≫ h) := congrArg (p ≫ ·) h₀
    _ = (p ≫ β) ≫ c ≫ v ≫ h := by rw [Category.assoc]
    _ = α ≫ (d ≫ c ≫ v) ≫ h := by rw [h₁]; simp only [Category.assoc]

#print axioms complexRelativeComplementDerivedReadout_cochain

end
end MumfordUpstream.ComplexSupportInjective
