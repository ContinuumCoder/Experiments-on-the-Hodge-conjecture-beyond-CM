import MumfordUpstream.ComplexRelativeSupportedGlobalReadout

/-! Reading the shifted relative target of ordinary localization in the
original injective support cochains. -/

namespace MumfordUpstream.ComplexSupportInjective

open CategoryTheory TopologicalSpace HomologicalComplex
open MumfordUpstream.RelativeOpenDeRhamCone MumfordUpstream.RelativeSheafRationalComplex
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev B := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf B
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
local instance relativeTargetSheafDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance relativeTargetGroupDerived : HasDerivedCategory B := HasDerivedCategory.standard _
local instance relativeTargetGlobalAdditive (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
private abbrev W (X : TopCat.{0}) (U : Opens X) := relativeOpenSubspace (U : Set X) (⊤ : Opens X)
private abbrev r (X : TopCat.{0}) (U : Opens X) := relativeSingularCochains C (TopCat.of (⊤ : Opens X)) (W X U)

variable (X : TopCat.{0}) [MetrizableSpace X] [StronglyLocallyContractibleSpace X] (U : Opens X)

/-- In the ordinary degree-five boundary the normalized shifted target
recovers the identical supported degree-six cochain comparison. -/
theorem relativeBettiToOrdinaryLocalizationGlobal_readout
    (hI : IsIso ((Γ X).rightDerivedFunctorPlusUnit.app (relativeSupportComplex X U))) :
    (relativeBettiToOrdinaryLocalizationGlobal X U 5).hom ≫ (ordinaryLocalizationGlobalShiftIso X U 5).hom ≫
        (additiveDerivedSectionsCochainReadout (Γ X) (relativeSupportComplex X U) hI 6).hom =
    (complexOrdinaryCohomologyExtendIso (r X U) 6).hom ≫
      homologyMap (relativeTopSingularSequenceMap X U).τ₁ 6 ≫
        homologyMap (singularToInjectiveSupportSequenceMap X U).τ₁ 6 := by
  let a := relativeBettiToDerivedSingularSupport X U ℂ 6
  let G := (Γ X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor B 6
  let p := G.mapIso (derivedComplexSingularSupportToInjective X U)
  let e := ordinaryLocalizationGlobalShiftIso X U 5
  let s := additiveDerivedSectionsCochainReadout (Γ X) (relativeSupportComplex X U) hI 6
  change (a.hom ≫ p.hom ≫ 𝟙 _ ≫ e.inv) ≫ e.hom ≫ s.hom = _
  simp only [Category.assoc,Category.id_comp,Iso.inv_hom_id_assoc]
  exact relativeBetti_readout_injectiveSupported X U 6 hI

#print axioms relativeBettiToOrdinaryLocalizationGlobal_readout

end
end MumfordUpstream.ComplexSupportInjective
