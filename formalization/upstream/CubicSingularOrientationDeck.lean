import MumfordUpstream.CubicSignOrientation
import MumfordUpstream.CubicAmbientSeparation
import MumfordUpstream.InvariantOpenCohomologyDeck

/-! # Geometric deck invariance of the normal orientation in the supported singular complex -/

namespace MumfordUpstream.CubicSingularOrientationDeck

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set HomologicalComplex
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open Mumford.RationalCoefficientSheaves
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicAmbientSeparation MumfordUpstream.CubicDivisorLocalOrientation
open MumfordUpstream.CubicSignOrientation MumfordUpstream.CubicNormalSupportSheaf
open MumfordUpstream.RelativeSupportPullback MumfordUpstream.SupportedSingularCohomologySheaf
open MumfordUpstream.SupportedSingularSheafDeck MumfordUpstream.SingularResolutionDeck
open MumfordUpstream.RelativeOpenPullbackCast
open MumfordUpstream.InvariantOpenCohomologyDeck

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev X := ambientTop
private abbrev O := ambientComplement
private abbrev Z := Set.range witnessInclusion
private abbrev E : X ≅ X := TopCat.isoOfHomeo ambientSignHomeomorphism
private abbrev C := ModuleCat.{0} ℚ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev F := TopCat.Sheaf.pushforward C E.hom
private abbrev P := TopCat.Sheaf.pushforward Ab E.hom
private abbrev G := rationalSheafForget X

local instance : T2Space X := compactAmbient_t2Space

/-- The actual ambient deck sign preserves the open cubic complement. -/
theorem ambientDeck_preimage_complement : (Opens.map E.hom).obj O = O := by
  ext x
  change ambientSignHomeomorphism x ∉ Z ↔ x ∉ Z
  constructor
  · intro h ⟨y, hy⟩
    apply h
    exact ⟨compactWitnessInvolution y, hy ▸ witnessInclusion_equivariant y⟩
  · intro h ⟨y, hy⟩
    apply h
    refine ⟨compactWitnessInvolution y, ?_⟩
    calc
      _ = ambientSignHomeomorphism (witnessInclusion y) := witnessInclusion_equivariant y
      _ = ambientSignHomeomorphism (ambientSignHomeomorphism x) := congrArg ambientSignHomeomorphism hy
      _ = x := ambientSignHomeomorphism.apply_symm_apply x

private abbrev S (V : Opens X) := supportedSingularComplex X V
private abbrev h := ambientDeck_preimage_complement

private lemma signRelativeSheafPullback_eq (n : ℕ) :
    signRelativeSheafPullback n = invariantOpenRelativeSheafDeck E O n h := by
  have hpre : MapsTo E.hom Zᶜ Zᶜ := fun x hx => (congrArg (fun U : Opens X => x ∈ U) h).mpr hx
  let hZ := witnessInclusion_isClosedEmbedding.isClosed_range
  exact relativeSupportSheafPullback_eq_open E.hom hZ hZ h hpre n

/-- The actual deck action on the supported singular cohomology sheaf of the
fixed compact cubic, using the canonical equality of the open complements. -/
def compactSupportedSingularDeck (n : ℕ) : (S O).homology (n : ℤ) ⟶
    P.obj ((S O).homology (n : ℤ)) :=
  invariantOpenSupportedCohomologyDeck E O n h

/-- The compact cubic's positive normal orientation, expressed in the
cohomology sheaf of the additive supported singular complex. -/
def compactSupportedSingularOrientation :
    G.obj (constantRationalSheaf X) ⟶ (S O).homology 2 :=
  G.map compactCubicOrientationMap ≫
    (relativeBettiToSupportedCohomologySheafIso X compactAmbient_open_paracompact O 2).hom

/-- The geometric deck sign fixes the supported singular orientation map. -/
theorem compactSupportedSingularOrientation_deck :
    compactSupportedSingularOrientation ≫ compactSupportedSingularDeck 2 =
      G.map (constantSheafRestriction E.hom) ≫ P.map compactSupportedSingularOrientation := by
  let r := signRelativeSheafPullback 2
  let a := G.map compactCubicOrientationMap
  let b := G.map (constantSheafRestriction E.hom)
  let s := (relativeBettiToSupportedCohomologySheafIso X compactAmbient_open_paracompact O 2).hom
  let t := compactSupportedSingularDeck 2
  have h₁ : s ≫ t = G.map r ≫ P.map s := by
    exact (invariantOpenSupportedCohomologyDeck_square E O 2 compactAmbient_open_paracompact h).trans
      (congrArg (fun f => G.map f ≫ P.map s) (signRelativeSheafPullback_eq 2).symm)
  have h₂ : a ≫ G.map r = b ≫ P.map a :=
    (G.map_comp _ _).symm.trans ((congrArg G.map compactCubicOrientationMap_sign).trans (G.map_comp _ _))
  change (a ≫ s) ≫ t = b ≫ P.map (a ≫ s)
  calc
    _ = a ≫ (s ≫ t) := Category.assoc _ _ _
    _ = (a ≫ G.map r) ≫ P.map s := (congrArg (a ≫ ·) h₁).trans (Category.assoc _ _ _).symm
    _ = (b ≫ P.map a) ≫ P.map s := congrArg (· ≫ P.map s) h₂
    _ = _ := (Category.assoc _ _ _).trans (congrArg (b ≫ ·) (P.map_comp _ _).symm)

#print axioms compactSupportedSingularOrientation_deck

end

end MumfordUpstream.CubicSingularOrientationDeck
