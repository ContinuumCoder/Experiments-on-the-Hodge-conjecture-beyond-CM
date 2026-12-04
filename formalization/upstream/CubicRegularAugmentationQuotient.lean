import MumfordUpstream.DeligneImageRegularStalks
import MumfordUpstream.CubicRegularSupportLine
import Mumford.SingleDegreeNormalization

/-! # The normal orientation and the intrinsic Deligne augmentation give the same regular quotient -/

namespace MumfordUpstream.CubicRegularAugmentationQuotient

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open Mumford.DeligneIntersectionComplex Mumford.SingleDegreeNormalization
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicRegularAmbient MumfordUpstream.CubicRelativePurity
open MumfordUpstream.CubicDivisorLocalOrientation MumfordUpstream.CubicNormalSupportSheaf
open MumfordUpstream.CubicRegularSupportLine
open MumfordUpstream.RationalTopologicalDirectImage
open MumfordUpstream.DerivedDeligneImageAugmentation MumfordUpstream.DeligneImageRegularStalks
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.LocalStalkQuasiIso.Constructions

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

private abbrev C := ModuleCat.{0} ℚ
local instance rationalHasSheafify (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) C := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget C) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)
local instance qDerived (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _

private abbrev X := ambientTop
private abbrev U := ambientRegularOpen
private abbrev W := ambientRegularTop
private abbrev Z := compactWitnessTop
private abbrev f : Z ⟶ X := TopCat.ofHom ⟨witnessInclusion, witnessInclusion_isClosedEmbedding.continuous⟩
private abbrev j := compactWitnessRegularInclusion
private abbrev k := U.inclusion'
private abbrev hj := compactWitnessRegularInclusion_isOpenEmbedding
private abbrev R := TopCat.Sheaf.pullback C k
private abbrev H := DerivedCategory.Plus.homologyFunctor (RationalSheaves X) 0
private abbrev L := H.obj ((derivedRationalPushforward f).obj compactWitnessDeligneComplex)
private abbrev A := constantRationalSheaf X
private abbrev N := ambientDivisorCohomologySheaf 2

/-- The constant augmentation of the actual closed Deligne image in its lowest cohomology. -/
def compactDeligneImageAugmentationH0 : A ⟶ L :=
  (singleCohomologyIso (RationalSheaves X) 0).inv.app A ≫
    H.map (deligneImageConstantAugmentation j hj f 4 (by decide))

private theorem augmentation_stalk_isIso (x : cubicRegularTop) :
    IsIso ((rationalStalkFunctor (f (j x))).map compactDeligneImageAugmentationH0) := by
  let B := rationalStalkFunctor (f (j x))
  let p := (singleCohomologyIso (RationalSheaves X) 0).inv.app A
  let q := H.map (deligneImageConstantAugmentation j hj f 4 (by decide))
  have hq : IsIso (B.map q) := deligneImageAugmentation_regular_stalk_isIso j hj f
    witnessInclusion_isClosedEmbedding 4 (by decide) x
  change IsIso (B.map (p ≫ q))
  rw [B.map_comp]
  infer_instance

private abbrev p := R.map compactCubicOrientationMap
private abbrev q := R.map compactDeligneImageAugmentationH0

/-- At a regular point of the cubic, the two orientation maps are isomorphisms
on stalks. Away from the cubic, both target stalks vanish. -/
theorem regular_quotients (x : W) :
    (IsIso ((rationalStalkFunctor x).map p) ∧ IsIso ((rationalStalkFunctor x).map q)) ∨
      (IsZero ((rationalStalkFunctor x).obj (R.obj N)) ∧ IsZero ((rationalStalkFunctor x).obj (R.obj L))) := by
  let e := stalkRationalPullbackIso k x
  by_cases h : x.val ∈ range witnessInclusion
  · obtain ⟨y, hy⟩ := h
    have hyReg : y ∈ compactWitnessRegularOpen :=
      (mem_ambientRegularOpen_iff y).mp (by rw [hy]; exact x.property)
    let z : cubicRegularTop := ⟨y, hyReg⟩
    have hf₁ : IsIso ((rationalStalkFunctor (k x)).map compactCubicOrientationMap) := by
      change IsIso ((rationalStalkFunctor x.val).map compactCubicOrientationMap)
      rw [← hy]
      exact compactCubicOrientationMap_stalk_isIso y hyReg
    have hf₂ : IsIso ((rationalStalkFunctor (k x)).map compactDeligneImageAugmentationH0) := by
      change IsIso ((rationalStalkFunctor x.val).map compactDeligneImageAugmentationH0)
      rw [← hy]
      exact augmentation_stalk_isIso z
    exact .inl ⟨(NatIso.isIso_map_iff e compactCubicOrientationMap).mp hf₁,
      (NatIso.isIso_map_iff e compactDeligneImageAugmentationH0).mp hf₂⟩
  · exact .inr ⟨(e.app N).isZero_iff.mp (compactCubicRelativeStalk_isZero_off 2 (k x) h),
      (e.app L).isZero_iff.mp (deligneImageCohomology_zero_off j hj f
        witnessInclusion_isClosedEmbedding 4 (k x) h)⟩

/-- The actual normal support sheaf and the lowest sheaf of the intrinsic
closed Deligne image agree as the same quotient of the ambient constants. -/
def compactRegularNormalizedDeligneOrientationIso : R.obj N ≅ R.obj L :=
  moduleSheafLocalQuotientIso p q regular_quotients

/-- The comparison sends the positive complex normal class to the intrinsic
constant augmentation on the regular locus. -/
theorem compactRegularNormalizedDeligneOrientationIso_comm :
    p ≫ compactRegularNormalizedDeligneOrientationIso.hom = q :=
  moduleSheafLocalQuotientIso_comm _ _ _

theorem compactRegularNormalOrientation_epi : Epi p :=
  moduleSheaf_localQuotient_epi _ _ regular_quotients

#print axioms compactRegularNormalizedDeligneOrientationIso_comm
#print axioms compactRegularNormalOrientation_epi

end

end MumfordUpstream.CubicRegularAugmentationQuotient
