import MumfordUpstream.ComplexLocalizationRelativeConnecting
import MumfordUpstream.ComplexRelativeOpenSource

/-! The connecting homomorphism on the derived ordinary localization
triangle agrees with the ordinary Betti boundary of the same pair. -/

namespace MumfordUpstream.ComplexSupportInjective

open CategoryTheory TopologicalSpace
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

private abbrev B := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf B
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev UC : ModuleCat.{0} ℂ ⥤ B := forget₂ _ _
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
local instance actualBoundarySheafDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance actualBoundaryGroupDerived : HasDerivedCategory B := HasDerivedCategory.standard _
local instance actualBoundaryGammaAdditive (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
private abbrev G (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor B 5
private abbrev W (X : TopCat.{0}) (U : Opens X) := relativeOpenSubspace (U : Set X) (⊤ : Opens X)
private abbrev Y (X : TopCat.{0}) (U : Opens X) := (Opens.toTopCat X).obj U

theorem ordinaryLocalizationBettiBoundary
    (X : TopCat.{0}) [MetrizableSpace X] [StronglyLocallyContractibleSpace X] (U : Opens X)
    [LocallyPathConnectedSpace (Y X U)] [StronglyLocallyContractibleSpace (Y X U)] [MetrizableSpace (Y X U)] :
    complexRelativeComplementDerivedReadout X U 5 ≫ (G X).map (ordinaryLocalizationTriangle X U).mor₂ =
      UC.map (relativeCohomologyConnecting C (TopCat.of (⊤ : Opens X)) (W X U) 5) ≫
        (relativeBettiToOrdinaryLocalizationGlobal X U 5).hom :=
  ordinaryLocalizationRelativeConnecting X U (relativeOpenSectionsUnit_isIso X U)
    (complexRelativeComplementDerivedReadout X U 5) (complexRelativeComplementDerivedReadout_cochain X U 5)

#print axioms ordinaryLocalizationBettiBoundary

theorem ordinaryLocalizationBettiBoundary_apply
    (X : TopCat.{0}) [MetrizableSpace X] [StronglyLocallyContractibleSpace X] (U : Opens X)
    [LocallyPathConnectedSpace (Y X U)] [StronglyLocallyContractibleSpace (Y X U)] [MetrizableSpace (Y X U)]
    (u : Basic.singularCohomology C (TopCat.of (W X U)) 5) :
    (G X).map (ordinaryLocalizationTriangle X U).mor₂
        (complexRelativeComplementDerivedReadout X U 5 u) =
      (relativeBettiToOrdinaryLocalizationGlobal X U 5).hom
        (relativeCohomologyConnecting C (TopCat.of (⊤ : Opens X)) (W X U) 5 u) :=
  congrArg (fun f : UC.obj (Basic.singularCohomology C (TopCat.of (W X U)) 5) ⟶
      (G X).obj (ordinaryLocalizationTriangle X U).obj₃ => f u)
    (ordinaryLocalizationBettiBoundary X U)

#print axioms ordinaryLocalizationBettiBoundary_apply

end
end MumfordUpstream.ComplexSupportInjective
