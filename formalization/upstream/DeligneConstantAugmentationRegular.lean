import MumfordUpstream.DeligneConstantAugmentation
import MumfordUpstream.RationalTopologicalDirectImage
import MumfordUpstream.RationalOrientationSheaf
import Mumford.CurveCompactImage
import Mumford.SingleDegreeNormalization

/-! # The ambient augmentation is the constant class on the regular locus -/

namespace MumfordUpstream.DeligneConstantAugmentationRegular

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport Mumford.CurveCompactImage
open Mumford.SingleDegreeNormalization
open MumfordUpstream.DeligneConstantAugmentation MumfordUpstream.RationalTopologicalDirectImage
open MumfordUpstream.RationalOrientationSheaf

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

local instance rationalHasDerived (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) :=
  HasDerivedCategory.standard _
local instance pushforwardAdditive {U X : TopCat.{0}} (f : U ⟶ X) :
    (rationalSheafPushforward f).Additive where map_add := by intros; apply Sheaf.hom_ext; rfl

private abbrev C := ModuleCat.{0} ℚ
local instance rationalHasSheafify (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) C := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget C) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

private abbrev H (X : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (RationalSheaves X) 0
private abbrev t (X : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves X)

private theorem truncationInclusion_homologyZero_isIso (X : TopCat.{0})
    (A : DerivedCategory.Plus (RationalSheaves X)) (n : ℤ) (hn : 0 ≤ n) :
    IsIso ((H X).map (((t X).truncLEι n).app A)) := by
  let T := ((t X).triangleLEGT n).obj A
  let hT := (t X).triangleLEGT_distinguished n A
  let H' := DerivedCategory.Plus.homologyFunctor (RationalSheaves X)
  let L := ((t X).truncGT n).obj A
  have : L.IsGE (n + 1) := inferInstance
  have hz : IsZero ((H' 0).obj L) := DerivedCategory.Plus.isZero_homology_of_isGE L (n + 1) 0 (by omega)
  have hp : IsZero ((H' (-1)).obj L) := DerivedCategory.Plus.isZero_homology_of_isGE L (n + 1) (-1) (by omega)
  have hm : Mono ((H' 0).map T.mor₁) :=
    ((H' 0).homologySequence_exact₁ T hT (-1) 0 (by decide)).mono_g (hp.eq_zero_of_src _)
  have he : Epi ((H' 0).map T.mor₁) :=
    ((H' 0).map_distinguished_exact T hT).epi_f (hz.eq_zero_of_tgt _)
  exact isIso_of_mono_of_epi ((H' 0).map T.mor₁)

/-- Derived constant restriction has isomorphic degree-zero stalks at
the image of an inducing map whose direct image is left exact. -/
theorem derivedConstantRestriction_imageStalk_isIso {U X : TopCat.{0}} (j : U ⟶ X)
    (hj : Topology.IsInducing j) [PreservesFiniteLimits (rationalSheafPushforward j)] (x : U) :
    IsIso ((rationalStalkFunctor (j x)).map ((H X).map (derivedConstantRestriction j))) := by
  let F := rationalSheafPushforward j
  let A := constantRationalSheaf U
  let K : CochainComplex.Plus (RationalSheaves U) :=
    ⟨(CochainComplex.singleFunctor _ 0).obj A, ⟨0, inferInstance⟩⟩
  let K₀ : CochainComplex.Plus (RationalSheaves X) :=
    ⟨(CochainComplex.singleFunctor _ 0).obj (F.obj A), ⟨0, inferInstance⟩⟩
  let Q := DerivedCategory.Plus.Q (C := RationalSheaves X)
  let e : F.mapCochainComplexPlus.obj K ≅ K₀ :=
    (CochainComplex.Plus.fullyFaithfulι _).preimageIso
      ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).app A)
  let : K.obj.IsStrictlyGE (0 : ℤ) := by dsimp [K]; infer_instance
  let u := F.rightDerivedFunctorPlusUnit.app K
  let : IsIso ((H X).map u) := derivedUnit_isIso_at_lowerBound F K 0
  let S := DerivedCategory.Plus.singleFunctor (RationalSheaves X) 0
  let B := rationalStalkFunctor (j x)
  let f := constantSheafRestriction j
  let g := (H X).map (S.map f)
  let s := singleCohomologyIso (RationalSheaves X) 0
  have hf : IsIso (B.map f) := constantRestriction_stalk_isIso j hj x
  have hg : IsIso (B.map g) := by
    have hn : g ≫ s.hom.app (F.obj A) = s.hom.app (constantRationalSheaf X) ≫ f := s.hom.naturality f
    have he : B.map g ≫ B.map (s.hom.app (F.obj A)) = B.map (s.hom.app (constantRationalSheaf X)) ≫ B.map f :=
      (B.map_comp _ _).symm.trans ((congrArg B.map hn).trans (B.map_comp _ _))
    exact IsIso.of_isIso_fac_right he
  change IsIso (B.map ((H X).map (S.map f ≫ (Q.mapIso e).inv ≫ u)))
  rw [(H X).map_comp, (H X).map_comp, B.map_comp, B.map_comp]
  infer_instance

/-- The ambient constant augmentation induces an isomorphism in degree zero
on every stalk of the actual regular locus. -/
theorem deligneConstantAugmentation_regular_stalk_isIso {U X : TopCat.{0}} (j : U ⟶ X)
    (hj : Topology.IsOpenEmbedding j) (d : ℕ) (hd : 1 ≤ d) (x : U) :
    IsIso ((rationalStalkFunctor (j x)).map ((H X).map (deligneConstantAugmentation j hj d hd))) := by
  let F := rationalSheafPushforward j
  let : hj.functor.IsContinuous (Opens.grothendieckTopology U) (Opens.grothendieckTopology X) :=
    Topology.IsOpenEmbedding.functor_isContinuous hj
  let adj : hj.sheafPullback C ⊣ F :=
    hj.isOpenMap.adjunction.sheafPushforwardContinuous (Opens.grothendieckTopology U)
      (Opens.grothendieckTopology X)
  let : F.IsRightAdjoint := adj.isRightAdjoint
  let B := rationalStalkFunctor (j x)
  have hr : IsIso (B.map ((H X).map (derivedConstantRestriction j))) :=
    derivedConstantRestriction_imageStalk_isIso j hj.isInducing x
  let p := deligneConstantAugmentation j hj d hd
  let q := ((t X).truncLEι ((d : ℤ) - 1)).app (untruncatedDeligneComplex j)
  have hq : IsIso ((H X).map q) := truncationInclusion_homologyZero_isIso X _
    ((d : ℤ) - 1) (by omega)
  have ha : p ≫ q = derivedConstantRestriction j := deligneConstantAugmentation_comp j hj d hd
  have h : B.map ((H X).map p) ≫ B.map ((H X).map q) = B.map ((H X).map (derivedConstantRestriction j)) := by
    rw [← B.map_comp, ← (H X).map_comp, ha]
  exact IsIso.of_isIso_fac_right h

#print axioms deligneConstantAugmentation_regular_stalk_isIso

end

end MumfordUpstream.DeligneConstantAugmentationRegular
