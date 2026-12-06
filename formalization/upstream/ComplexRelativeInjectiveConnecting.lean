import MumfordUpstream.ComplexRelativeSingularConnecting
import MumfordUpstream.ComplexSingularSupportDerived

/-! The raw relative connecting read in the injective localization sequence. -/

namespace MumfordUpstream.ComplexSupportInjective

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open MumfordUpstream.ComplexSingularSupportDerived
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Support OAI.AlgebraicTopology.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev B := AddCommGrpCat.{0}
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev UC : ModuleCat.{0} ℂ ⥤ B := forget₂ _ _
private abbrev top (X : TopCat.{0}) : Opens X := ⊤

variable (X : TopCat.{0}) [MetrizableSpace X] [StronglyLocallyContractibleSpace X] (U : Opens X)

private abbrev W := relativeOpenSubspace (U : Set X) (top X)
private abbrev raw := relativeCochainSequence C (TopCat.of (top X)) (W X U)
private abbrev s := supportRestrictionSectionsComplexShortComplex X U (top X) (complexConstantInjectiveComplex X)

theorem injectiveSupportSections_shortExact : (s X U).ShortExact :=
  FlasqueComparison.TopCat.Sheaf.supportRestrictionSectionsComplexShortComplex_shortExact_of_flasque
    X U ⊤ _ (fun n => OAI.AlgebraicTopology.Sheaf.InjectiveFlasque.TopCat.injective_isFlasque X _)

/-- The actual comparison of resolutions on supported, ambient, and
open cochains before cohomology. -/
def singularToInjectiveSupportSequenceMap :=
  ((supportEvaluation X (top X)).mapHomologicalComplex (.up ℤ)).mapShortComplex.map
    (FlasqueComparison.TopCat.Sheaf.supportRestrictionComplexShortComplexMap X U (complexSingularToInjective X))

theorem complexOrdinaryRelativeConnecting_toInjective (n : ℕ) :
    let b := relativeTopSingularSequenceMap X U
    let a := singularToInjectiveSupportSequenceMap X U
    UC.map (relativeCohomologyConnecting C (TopCat.of (top X)) (W X U) n) ≫
      (complexOrdinaryCohomologyExtendIso (raw X U).X₁ (n+1)).hom ≫ homologyMap b.τ₁ ((n:ℤ)+1) ≫
      homologyMap a.τ₁ ((n:ℤ)+1) =
    (complexOrdinaryCohomologyExtendIso (raw X U).X₃ n).hom ≫ homologyMap b.τ₃ (n:ℤ) ≫
      homologyMap a.τ₃ (n:ℤ) ≫ (injectiveSupportSections_shortExact X U).δ (n:ℤ) ((n:ℤ)+1) rfl := by
  intro b a
  have h := complexOrdinaryRelativeConnecting_toAmbient X U n
  have h' := complexSingularToInjective_connecting X U (top X) (n:ℤ)
  erw [reassoc_of% h]
  erw [h']
  rfl

#print axioms complexOrdinaryRelativeConnecting_toInjective

end
end MumfordUpstream.ComplexSupportInjective
