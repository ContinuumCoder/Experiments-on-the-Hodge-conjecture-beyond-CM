import MumfordUpstream.RegularOrientationBettiSquare

/-! The orientation target is read by the original additive relative
Betti comparison to the actual injective support complex. -/

namespace MumfordUpstream.ComplexRegularSupportLine

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open MumfordUpstream.ComplexSupportInjective
open MumfordUpstream.RelativeSheafRationalComplex
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

private abbrev B := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℂ
private abbrev UC : C ⥤ B := forget₂ _ _
private abbrev A (X : TopCat.{0}) := X.Sheaf B
private abbrev Γ (X : TopCat.{0}) :=
  FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X

local instance relativeTargetSheafDerived (X : TopCat.{0}) : HasDerivedCategory (A X) :=
  HasDerivedCategory.standard _
local instance relativeTargetGroupDerived : HasDerivedCategory B := HasDerivedCategory.standard _
local instance relativeTargetGlobalAdditive (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩

theorem relativeBettiToAdditiveNormalTarget_eq (X : TopCat.{0}) [MetrizableSpace X]
    [StronglyLocallyContractibleSpace X] (V : Opens X) :
    relativeBettiToAdditiveNormalTarget X V =
      relativeBettiToDerivedSingularSupport X V ℂ 6 ≪≫
        ((Γ X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor B 6).mapIso
          (derivedComplexSingularSupportToInjective X V) := by
  apply Iso.ext
  let F := (Γ X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor B 6
  let e := complexRelativeBettiToSupportedGlobal X V 6
  let s := complexRelativeSupportGlobalUnderlyingIso X V 6
  let t := derivedComplexSingularSupportToInjective X V
  change UC.map e.hom ≫ (regularComplexOrientationTargetGlobalUnderlying V 6).hom =
    (relativeBettiToDerivedSingularSupport X V ℂ 6).hom ≫ (F.mapIso t).hom
  rw [regularComplexOrientationTargetGlobalUnderlying_eq]
  change UC.map e.hom ≫ s.hom ≫ (F.mapIso t).hom = _
  erw [← Category.assoc,complexRelativeBettiToSupportedGlobal_underlying]

#print axioms relativeBettiToAdditiveNormalTarget_eq

end
end MumfordUpstream.ComplexRegularSupportLine
