import MumfordUpstream.CubicSupportRegularDeckLift
import MumfordUpstream.OpenRestrictionCounit

/-! # Extending a prescribed normal-line comparison to the actual supported complex -/

namespace MumfordUpstream.CubicSupportNormalizedLift

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves Mumford.SingleDegreeNormalization
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicRegularAmbient
open MumfordUpstream.CubicSupportDeligneComparison MumfordUpstream.CubicSupportExcision
open MumfordUpstream.CubicRegularSupportedComplex MumfordUpstream.CubicRegularDeligneOrientation
open MumfordUpstream.OpenRestrictionCounit MumfordUpstream.DerivedRestrictionTruncation
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 980000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev AS (X : TopCat.{0}) := X.Sheaf Ab
private abbrev X : TopCat.{0} := ambientTop
private abbrev U := ambientRegularOpen
private abbrev W : TopCat.{0} := ambientRegularTop
local instance sheafDerived (T : TopCat.{0}) : HasDerivedCategory (AS T) := HasDerivedCategory.standard _
local instance ambientDerived : HasDerivedCategory (AS X) := HasDerivedCategory.standard _
local instance regularDerived : HasDerivedCategory (AS W) := HasDerivedCategory.standard _

private abbrev F := TopCat.Sheaf.pushforward Ab U.inclusion'
private abbrev R := U.isOpenEmbedding.sheafPullback Ab
local instance F_additive : F.Additive where map_add := by intros; rfl
local instance R_additive : R.Additive := OpenRestriction.TopCat.openSheafRestriction_additive X U
local instance R_limits : PreservesFiniteLimits R := OpenRestriction.TopCat.openSheafRestriction_preservesFiniteLimits X U
local instance R_colimits : PreservesFiniteColimits R := OpenRestriction.TopCat.openSheafRestriction_preservesFiniteColimits X U
local instance supported_additive : (sheafSectionsSupportedOutside X ambientComplement).Additive where
  map_add {F G} f g := by
    apply (cancel_mono (kernel.ι _)).mp
    simp [sheafSectionsSupportedOutside,Preadditive.add_comp,Preadditive.comp_add]

private abbrev t := DerivedCategory.Plus.TStructure.t (C := AS X)
private abbrev T := (t.truncLE 5).obj compactCubicAdditiveSupportModel
private abbrev P := R.rightDerivedFunctorPlus
private abbrev H := DerivedCategory.Plus.homologyFunctor (AS W) 2
private abbrev S := DerivedCategory.Plus.singleFunctor (AS W) 2

private abbrev E := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex X
private abbrev K : CochainComplex.Plus (AS X) :=
  ⟨E, ⟨0,SingularFlasqueModel.Singular.rationalConstantInjectiveComplex_isStrictlyGE X⟩⟩
private abbrev A : DerivedCategory.Plus (AS W) := (DerivedCategory.Plus.Q (C := AS W)).obj
  ((sheafSectionsSupportedOutside X ambientComplement ⋙ R).mapCochainComplexPlus.obj K)
private abbrev q := compactCubicSupportExcisionIso
private abbrev a := OpenRestriction.TopCat.openSheafRestrictionAdjunction X U
private abbrev h := openSheafRestrictionCounit_isIso X U
private abbrev B := (rationalSheafForget W).obj ((rationalSheafPushforward regularCubicInclusion).obj
  (constantRationalSheaf cubicRegularTop))
private abbrev s := DerivedCategory.Plus.TStructure.t (C := AS W)

private theorem regularSupport_isLE : A.IsLE 5 := by
  let d := compactRegularOrientedSingleIso
  let : (S.obj B).IsLE 2 := inferInstance
  let : A.IsLE 2 := s.isLE_of_iso d.symm 2
  exact s.isLE_of_le A 2 5 (by decide)

private def regularPureIso : P.obj T ≅ S.obj B := by
  let : A.IsLE 5 := regularSupport_isLE
  exact P.mapIso q ≪≫ restrictLowerDerivedImageIso R F a h 5 A ≪≫ compactRegularOrientedSingleIso

/-- The ordinary degree-two restriction of the lower support truncation
is the rational constant line on the regular divisor. -/
def compactSupportRegularLineH2Iso : (P ⋙ H).obj T ≅ B :=
  H.mapIso regularPureIso ≪≫ (singleCohomologyIso (AS W) 2).app B

private def pureIsoOfH2 (A₀ B₀ : DerivedCategory.Plus (AS W))
    (p : A₀ ≅ S.obj B) (q : B₀ ≅ S.obj B) (e : H.obj A₀ ≅ H.obj B₀) : A₀ ≅ B₀ :=
  let z := H.mapIso p ≪≫ (singleCohomologyIso (AS W) 2).app B
  let w := H.mapIso q ≪≫ (singleCohomologyIso (AS W) 2).app B
  p ≪≫ S.mapIso (z.symm ≪≫ e ≪≫ w) ≪≫ q.symm

private theorem pureIsoOfH2_homology (A₀ B₀ : DerivedCategory.Plus (AS W))
    (p : A₀ ≅ S.obj B) (q : B₀ ≅ S.obj B) (e : H.obj A₀ ≅ H.obj B₀) :
    H.map (pureIsoOfH2 A₀ B₀ p q e).hom = e.hom := by
  let z := H.mapIso p ≪≫ (singleCohomologyIso (AS W) 2).app B
  let w := H.mapIso q ≪≫ (singleCohomologyIso (AS W) 2).app B
  let c := (singleCohomologyIso (AS W) 2).app B
  let e₀ := z.symm ≪≫ e ≪≫ w
  have hn : H.map (S.map e₀.hom) ≫ c.hom = c.hom ≫ e₀.hom :=
    (singleCohomologyIso (AS W) 2).hom.naturality e₀.hom
  have hs : H.map (S.map e₀.hom) = c.hom ≫ e₀.hom ≫ c.inv := by
    apply (cancel_mono c.hom).mp
    rw [hn]
    simp only [Category.assoc, c.inv_hom_id, Category.comp_id]
  have hp : H.map p.hom = z.hom ≫ c.inv := by
    change H.map p.hom = (H.map p.hom ≫ c.hom) ≫ c.inv
    rw [Category.assoc, c.hom_inv_id]
    exact (Category.comp_id _).symm
  have hq : H.map q.inv = c.hom ≫ w.inv := by
    change H.map q.inv = c.hom ≫ c.inv ≫ H.map q.inv
    exact (c.hom_inv_id_assoc _).symm
  change H.map (p.hom ≫ S.map e₀.hom ≫ q.inv) = e.hom
  rw [H.map_comp, H.map_comp, hp, hq, hs]
  change (z.hom ≫ c.inv) ≫ (c.hom ≫ (z.inv ≫ e.hom ≫ w.hom) ≫ c.inv) ≫ c.hom ≫ w.inv = _
  simp only [Category.assoc, c.inv_hom_id_assoc, z.hom_inv_id_assoc, w.hom_inv_id, Category.comp_id]

/-- An existing comparison between the support truncation and another
derived object can be normalized to any prescribed regular orientation map. -/
def compactSupportComparisonNormalized {L : DerivedCategory.Plus (AS X)} (v : T ≅ L)
    (e : (P ⋙ H).obj T ≅ (P ⋙ H).obj L) : T ≅ L := by
  let : A.IsLE 5 := regularSupport_isLE
  let u := pureIsoOfH2 (P.obj T) (P.obj L) regularPureIso ((P.mapIso v).symm ≪≫ regularPureIso) e
  exact liftLowerRestrictionIso R F a h 5 q (v.symm ≪≫ q) u

/-- The normalized comparison induces exactly the prescribed map on the
regular degree-two cohomology sheaf. -/
theorem compactSupportComparisonNormalized_homology {L : DerivedCategory.Plus (AS X)} (v : T ≅ L)
    (e : (P ⋙ H).obj T ≅ (P ⋙ H).obj L) :
    (P ⋙ H).map (compactSupportComparisonNormalized v e).hom = e.hom := by
  let : A.IsLE 5 := regularSupport_isLE
  let u := pureIsoOfH2 (P.obj T) (P.obj L) regularPureIso ((P.mapIso v).symm ≪≫ regularPureIso) e
  have hu := liftLowerRestrictionIso_restriction R F a h 5 q (v.symm ≪≫ q) u
  change H.map (P.map (liftLowerRestrictionIso R F a h 5 q (v.symm ≪≫ q) u).hom) = e.hom
  rw [hu]
  exact pureIsoOfH2_homology _ _ _ _ e

#print axioms compactSupportComparisonNormalized_homology

end

end MumfordUpstream.CubicSupportNormalizedLift
