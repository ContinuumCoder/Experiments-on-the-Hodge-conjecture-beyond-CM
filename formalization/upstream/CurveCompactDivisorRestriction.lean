import MumfordUpstream.CurveCompactDivisorGysin
import MumfordUpstream.RationalOpenBaseChangeMate
import MumfordUpstream.RationalOpenRestrictionCounit

/-! # The compact divisor classes use actual total-space restriction -/

namespace MumfordUpstream.CurveCompactDivisorRestriction

open CategoryTheory Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.CurveLerayShift Mumford.CurveSheafLifting Mumford.DerivedOpenSupport
open Mumford.RationalLerayEdgeNaturality Mumford.SingleDegreeNormalization
open MumfordUpstream.CurveCompactParabolicLeray MumfordUpstream.CurveCoverCompactImage
open MumfordUpstream.CurveCompactDivisorGysin MumfordUpstream.RationalDirectImageOpenBaseChange
open MumfordUpstream.RationalOpenBaseChangeMate MumfordUpstream.RationalOpenRestrictionCounit

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000

private abbrev Q := ModuleCat.{0} ℚ
local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Q := HasDerivedCategory.standard _

private abbrev opTop {B : TopCat.{0}} (V : Opens B) := (Opens.toTopCat B).obj V
local instance {B : TopCat.{0}} (V : Opens B) : (openRestriction V).Additive where map_add := rfl
local instance {B : TopCat.{0}} (V : Opens B) : PreservesFiniteLimits (openRestriction V) := by
  let R := openRestriction V
  let F := sheafToPresheaf (Opens.grothendieckTopology (opTop V)) Q
  let G := sheafToPresheaf (Opens.grothendieckTopology B) Q
  let E := (Functor.whiskeringLeft _ _ Q).obj V.isOpenEmbedding.functor.op
  have : PreservesFiniteLimits (R ⋙ F) := by
    change PreservesFiniteLimits (G ⋙ E)
    exact comp_preservesFiniteLimits G E
  constructor
  intro J _ _
  let hF : ReflectsLimitsOfShape J F := inferInstance
  exact @preservesLimitsOfShape_of_reflects_of_preserves _ _ _ _ _ _ _ _ R F inferInstance hF

local instance {B : TopCat.{0}} (V : Opens B) : PreservesFiniteColimits (openRestriction V) :=
  preservesFiniteColimits_of_natIso (V.isOpenEmbedding.sheafPullbackIso Q)

private abbrev D (S : TopCat.{0}) := DerivedCategory.Plus (RationalSheaves S)
private abbrev t (S : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)
private abbrev H (S : TopCat.{0}) (n : ℤ) := rationalHypercohomology S n
private abbrev h (S : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (RationalSheaves S)
private abbrev s (S : TopCat.{0}) := DerivedCategory.Plus.singleFunctor (RationalSheaves S)

variable {E B : TopCat.{0}} (g : E ⟶ B) (V : Opens B)

private abbrev S := opTop V
private abbrev W := (Opens.map g).obj V
private abbrev K := directImageConstant (restrictedMap g V)
private abbrev F := (h (S V) 2).obj (K g V)
private abbrev T := ((t B).truncLE 2).obj ((derivedRationalPushforward V.inclusion').obj ((s (S V) 2).obj (F g V)))
private abbrev A := openRestrictionAdjunction V
private abbrev ha := rationalOpenRestrictionCounit_isIso V
private abbrev e := directImageConstantOpenBaseChangeIso g V
private abbrev C3 := hypercohomology_pushforwardIso (restrictedMap g V) 3 (constantRationalComplex (opTop (W g V)))

/-- The compact source is (H^3) of the original total-space model.
Its contribution uses the literal open restriction on that space and
the native degree-two Gysin morphism on the smooth open. -/
theorem compactDivisorGysin_totalRestriction {L : D (S V)}
    (m : T g V ⟶ directImageConstant g) (u : (K g V)⟦(-2 : ℤ)⟧ ⟶ L)
    (hm : (singleCohomologyIso (RationalSheaves (S V)) 2).inv.app (F g V) ≫
      (h (S V) 2).map (compactDivisorLocalLayer V.inclusion' (openRestriction V) (A V) (ha V) (e g V) m) = 𝟙 _)
    (hAff : IsIso ((firstStepToDegreeOne (S V) 2).app (K g V)))
    (x : rationalSheafCohomology (S V) 1 (F g V)) (hx : x ∈ parabolicImage V.inclusion' (F g V)) :
    ∃ (z : rationalSheafCohomology E 3 (constantRationalSheaf E))
      (w : (H (S V) 5).obj (((t (S V)).truncLT 5).obj L)),
      firstStepInclusion L 5 w = shiftedCohomologyMap 2 3 u
        ((C3 g V).inv (restrictCohomology (W g V).inclusion' (W g V).isOpenEmbedding 3 z)) ∧
      (firstStepToDegreeOne (S V) 4).app L w = sheafCohomologyMap
        (compactDivisorGysinCoefficient V.inclusion' (openRestriction V) (A V) (ha V) (e g V) m u) 1 x := by
  obtain ⟨z, w, hw, hxw⟩ := compactDivisorGysin_firstLeray V.inclusion' (openRestriction V) (A V) (ha V) (e g V) m
    u hm hAff x hx
  let C := hypercohomology_pushforwardIso g 3 (constantRationalComplex E)
  refine ⟨C.hom z, w, ?_, hxw⟩
  have hu := ConcreteCategory.congr_hom (compactToOpenLerayRestriction_eq_totalRestriction g V 3) z
  change (C3 g V).hom (compactToOpenLerayRestriction g V 3 z) =
    restrictCohomology (W g V).inclusion' (W g V).isOpenEmbedding 3 (C.hom z) at hu
  have hnorm : compactToOpenLerayRestriction g V 3 z =
      (C3 g V).inv (restrictCohomology (W g V).inclusion' (W g V).isOpenEmbedding 3 (C.hom z)) := by
    rw [← hu]
    exact (ConcreteCategory.congr_hom (C3 g V).hom_inv_id (compactToOpenLerayRestriction g V 3 z)).symm
  change firstStepInclusion L 5 w = shiftedCohomologyMap 2 3 u (compactToOpenLerayRestriction g V 3 z) at hw
  rw [hnorm] at hw
  exact hw

#print axioms compactDivisorGysin_totalRestriction

end

end MumfordUpstream.CurveCompactDivisorRestriction
