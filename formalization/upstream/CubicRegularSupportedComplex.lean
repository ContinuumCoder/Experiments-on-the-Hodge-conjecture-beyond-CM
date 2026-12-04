import MumfordUpstream.CubicRelativeSupportNormalization
import MumfordUpstream.CubicRegularSupportLine
import MumfordUpstream.SupportedDerivedRestriction

/-! # Purity of the supported injective complex on the regular ambient open -/

namespace MumfordUpstream.CubicRegularSupportedComplex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicRelativePurity MumfordUpstream.CubicDivisorLocalOrientation
open MumfordUpstream.CubicNormalSupportSheaf MumfordUpstream.CubicRelativeSupportNormalization
open MumfordUpstream.CubicRegularAmbient MumfordUpstream.CubicRegularSupportLine
open MumfordUpstream.RationalTopologicalDirectImage
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev C := ModuleCat.{0} ℚ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev qAb := AddCommGrpCat.of ℚ
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X

local instance rationalHasSheafify (X : TopCat.{0}) : HasSheafify (J X) C := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget C) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance rationalPreservesFilteredColimits : PreservesFilteredColimitsOfSize.{0, 0} (forget C) :=
  preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _

local instance ambientHasDerived (X : TopCat.{0}) : HasDerivedCategory (ASh X) := HasDerivedCategory.standard _

private abbrev A := ambientTop
private abbrev U := ambientRegularOpen
private abbrev k := U.inclusion'
private abbrev V := ambientComplement
private abbrev W := ambientRegularTop
private abbrev i := regularCubicInclusion
private abbrev I := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex A
private abbrev J₀ : CochainComplex.Plus (ASh A) :=
  ⟨I, ⟨0, SingularFlasqueModel.Singular.rationalConstantInjectiveComplex_isStrictlyGE A⟩⟩
private abbrev P := U.isOpenEmbedding.sheafPullback Ab
private abbrev R := TopCat.Sheaf.pullback C k

local instance : P.Additive := OpenRestriction.TopCat.openSheafRestriction_additive A U
local instance : (sheafSectionsSupportedOutside A V).Additive where
  map_add {F G} f g := by
    apply (cancel_mono (kernel.ι _)).1
    rw [Preadditive.add_comp]
    simp [sheafSectionsSupportedOutside, Preadditive.comp_add]

private abbrev K : CochainComplex.Plus (ASh W) :=
  ((sheafSectionsSupportedOutside A V ⋙ P).mapCochainComplexPlus).obj J₀

private def supportedRestrictionCohomologyForgetIso (n : ℕ) :
    K.obj.homology (n : ℤ) ≅ (rationalSheafForget W).obj (R.obj (ambientDivisorCohomologySheaf n)) := by
  let : PreservesFiniteLimits P := OpenRestriction.TopCat.openSheafRestriction_preservesFiniteLimits A U
  let : PreservesFiniteColimits P := OpenRestriction.TopCat.openSheafRestriction_preservesFiniteColimits A U
  let L := ((sheafSectionsSupportedOutside A V).mapHomologicalComplex (.up ℤ)).obj I
  let e := ambientSupportedCohomologySheafIso n
  let s := (U.isOpenEmbedding.sheafPullbackIso C).app (ambientDivisorCohomologySheaf n)
  exact (L.sc (n : ℤ)).mapHomologyIso P ≪≫ P.mapIso e ≪≫ (rationalSheafForget W).mapIso s.symm

private theorem regularRelativeCohomologySheaf_isZero (n : ℕ) (hn : n ≠ 2) :
    IsZero (R.obj (ambientDivisorCohomologySheaf n)) := by
  apply (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mpr
  intro x
  apply ((stalkRationalPullbackIso k x).app (ambientDivisorCohomologySheaf n)).isZero_iff.mp
  by_cases h : x ∈ range i
  · obtain ⟨a, rfl⟩ := h
    exact (ambientDivisorCohomologySheafStalkIso n (witnessInclusion a.val)).isZero_iff.mpr
      (compactWitnessRelativeCohomologyStalk_isZero a.val a.property n hn)
  · apply compactCubicRelativeStalk_isZero_off
    intro h'
    apply h
    rw [regularCubicInclusion_range]
    exact h'

private theorem regularSupportedComplex_cohomology_isZero (n : ℤ) (hn : n ≠ 2) :
    IsZero (K.obj.homology n) := by
  by_cases h0 : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    exact (supportedRestrictionCohomologyForgetIso m).isZero_iff.mpr
      ((rationalSheafForget W).map_isZero (regularRelativeCohomologySheaf_isZero m (by omega)))
  · have : K.obj.IsStrictlyGE 0 := by
      let : I.IsStrictlyGE 0 := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex_isStrictlyGE A
      change CochainComplex.IsStrictlyGE
        (((sheafSectionsSupportedOutside A V ⋙ P).mapHomologicalComplex (.up ℤ)).obj I) 0
      infer_instance
    exact K.obj.isZero_of_isGE 0 n (by omega)

private def closedRegularAdditiveConstant : ASh W :=
  (TopCat.Sheaf.pushforward Ab i).obj ((constantSheaf (J cubicRegularTop) Ab).obj qAb)

/-- In degree two the restriction of the actual ambient supported injective complex
is the closed direct image of the rational constants, regarded as additive groups. -/
def compactCubicRegularSupportedCohomologyIso : K.obj.homology 2 ≅ closedRegularAdditiveConstant :=
  supportedRestrictionCohomologyForgetIso 2 ≪≫
    (rationalSheafForget W).mapIso compactCubicRegularSupportLineIso.symm ≪≫
    (rationalSheafForgetPushforwardIso i).app (constantRationalSheaf cubicRegularTop) ≪≫
    (TopCat.Sheaf.pushforward Ab i).mapIso (rationalSheafForgetConstantIso cubicRegularTop)

def pureDerivedIso {D : Type*} [Category D] [Abelian D] [HasDerivedCategory D]
    (X : DerivedCategory.Plus D) (n : ℤ) [X.IsGE n] [X.IsLE n] :
    X ≅ (DerivedCategory.Plus.singleFunctor D n).obj ((DerivedCategory.Plus.homologyFunctor D n).obj X) := by
  let F := DerivedCategory.Plus.ι (C := D)
  let G := DerivedCategory.homologyFunctor D n
  let I := DerivedCategory.singleFunctor D n
  let : (F.obj X).IsGE n := (X.isGE_ι_obj_iff n).2 inferInstance
  let : (F.obj X).IsLE n := (X.isLE_ι_obj_iff n).2 inferInstance
  apply Classical.choice
  obtain ⟨M, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE (F.obj X) n
  let eH : G.obj (F.obj X) ≅ M := G.mapIso e ≪≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso D n).app M
  exact ⟨F.preimageIso (e ≪≫ I.mapIso eH.symm ≪≫ ((DerivedCategory.Plus.singleFunctorιIso (C := D) n).app _).symm)⟩

/-- Over the regular ambient open the actual supported injective complex has a
single cohomology sheaf, the closed direct image of the regular cubic's constants in degree two. -/
def compactCubicRegularSupportedComplexIso : DerivedCategory.Plus.Q.obj K ≅
    (DerivedCategory.Plus.singleFunctor (ASh W) 2).obj closedRegularAdditiveConstant := by
  let L := (DerivedCategory.Plus.Q (C := ASh W)).obj K
  let F := DerivedCategory.Plus.ι (C := ASh W)
  have hZero (n : ℤ) (hn : n ≠ 2) : IsZero ((DerivedCategory.homologyFunctor (ASh W) n).obj (F.obj L)) :=
    ((DerivedCategory.homologyFunctorFactors (ASh W) n).app K.obj).isZero_iff.mpr
      (regularSupportedComplex_cohomology_isZero n hn)
  let : L.IsGE 2 := (L.isGE_ι_obj_iff 2).1 ((DerivedCategory.isGE_iff (F.obj L) 2).2 (fun n hn => hZero n (by omega)))
  let : L.IsLE 2 := (L.isLE_ι_obj_iff 2).1 ((DerivedCategory.isLE_iff (F.obj L) 2).2 (fun n hn => hZero n (by omega)))
  exact pureDerivedIso L 2 ≪≫ (DerivedCategory.Plus.singleFunctor (ASh W) 2).mapIso
    (((DerivedCategory.homologyFunctorFactors (ASh W) 2).app K.obj) ≪≫ compactCubicRegularSupportedCohomologyIso)

#print axioms compactCubicRegularSupportedComplexIso

end

end MumfordUpstream.CubicRegularSupportedComplex
