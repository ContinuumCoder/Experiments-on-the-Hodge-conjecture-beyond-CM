import MumfordUpstream.SupportPushforwardNaturality
import MumfordUpstream.SupportedSingularBettiPullback

/-! Relative cochain pullback is the actual map of rational supported
singular sheaf complexes. The ambient map need not be a homeomorphism. -/

namespace MumfordUpstream.RationalSupportedSingularPullback

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open MumfordUpstream.SupportPushforwardNaturality MumfordUpstream.SupportedSingularCoefficientComparison
open OAI.AlgebraicTopology.Singular
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev c := ComplexShape.up ℕ
private abbrev K (X : TopCat.{0}) := SheafCochain.singularCochainSheafComplex ℚ X
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward Ab f
private abbrev L (X : TopCat.{0}) (O : Opens X) := sheafSectionsSupportedOutside X O
private abbrev E (X : TopCat.{0}) (W : Opens X) := (supportEvaluation X W).mapHomologicalComplex c

local instance {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive := ⟨by intros; rfl⟩
local instance (X : TopCat.{0}) (O : Opens X) : (L X O).Additive where
  map_add {F G} f g := by
    apply (cancel_mono (kernel.ι _)).mp
    simp [L,sheafSectionsSupportedOutside,Preadditive.add_comp,Preadditive.comp_add]

private abbrev S (X : TopCat.{0}) (O : Opens X) := ((L X O).mapHomologicalComplex c).obj (K X)
private abbrev i (X : TopCat.{0}) (O : Opens X) :=
  ((sheafSectionsSupportedOutsideInclusion X O).mapHomologicalComplex c).app (K X)
private abbrev pull {X Y : TopCat.{0}} (f : X ⟶ Y) (O : Opens Y) := (Opens.map f).obj O

/-- The rational supported singular sheaf map associated to pullback of
the ambient pair, using the actual inverse image of its complement. -/
def supportedSingularPullback {X Y : TopCat.{0}} (f : X ⟶ Y) (O : Opens Y) :
    S Y O ⟶ ((P f).mapHomologicalComplex c).obj (S X (pull f O)) :=
  ((L Y O).mapHomologicalComplex c).map (SheafCochainRestriction.singularRestrictionSheafComplex ℚ f) ≫
    (NatIso.mapHomologicalComplex (supportPushforwardNatIso f O) c).hom.app (K X)

private theorem supportedSingularPullback_inclusion {X Y : TopCat.{0}} (f : X ⟶ Y) (O : Opens Y) :
    supportedSingularPullback f O ≫ ((P f).mapHomologicalComplex c).map (i X (pull f O)) =
      i Y O ≫ SheafCochainRestriction.singularRestrictionSheafComplex ℚ f := by
  let a := (NatIso.mapHomologicalComplex (supportPushforwardNatIso f O) c).hom.app (K X)
  let b := SheafCochainRestriction.singularRestrictionSheafComplex ℚ f
  let u := (sheafSectionsSupportedOutsideInclusion Y O).mapHomologicalComplex c
  let K' := ((P f).mapHomologicalComplex c).obj (K X)
  have h : a ≫ ((P f).mapHomologicalComplex c).map (i X (pull f O)) = u.app K' := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact supportPushforwardIso_inclusion f O ((K X).X n)
  change (((L Y O).mapHomologicalComplex c).map b ≫ a) ≫ _ = _
  rw [Category.assoc,h]
  exact u.naturality b

private theorem sectionInclusion_mono (X : TopCat.{0}) (O W : Opens X) : Mono ((E X W).map (i X O)) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  let F := supportEvaluation X W
  let J := sheafToPresheaf (Opens.grothendieckTopology X) Ab
  let : PreservesFiniteLimits J := CategoryTheory.Sheaf.instPreservesFiniteLimitsFunctorOppositeSheafToPresheafOfHasFiniteLimits
  let : PreservesFiniteLimits F := comp_preservesFiniteLimits J _
  change Mono (F.map (kernel.ι ((toOpenRestrictionPushforward X O).app ((K X).X n))))
  infer_instance

/-- On every actual open the sheaf map reads the normalized ordinary
relative pullback. -/
theorem supportedSingularPullback_sections {X Y : TopCat.{0}} (f : X ⟶ Y) (O W : Opens Y) :
    (E Y W).map (supportedSingularPullback f O) = additiveSupportedSectionsPullback f O W := by
  let j := (E X (pull f W)).map (i X (pull f O))
  let : Mono j := sectionInclusion_mono X (pull f O) (pull f W)
  apply (cancel_mono j).mp
  have h : (E Y W).map (((P f).mapHomologicalComplex c).map (i X (pull f O))) = j := rfl
  rw [← h,← (E Y W).map_comp,supportedSingularPullback_inclusion,(E Y W).map_comp]
  exact (additiveSupportedSectionsPullback_inclusion f O W).symm

#print axioms supportedSingularPullback_sections

end
end MumfordUpstream.RationalSupportedSingularPullback
