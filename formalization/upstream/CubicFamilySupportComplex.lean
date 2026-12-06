import MumfordUpstream.CubicFamilySupportLine
import MumfordUpstream.CubicRegularSupportedComplex

/-! On removing the two moving sections, the actual supported injective
complex is the regular cubic's constant sheaf in the normal degree. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open Mumford.CubicPlaneConfiguration Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open MumfordUpstream.CubicRegularSupportedComplex MumfordUpstream.CubicRelativeSupportNormalization
open MumfordUpstream.RationalTopologicalDirectImage
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private abbrev C := ModuleCat.{0} ℚ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev qAb := AddCommGrpCat.of ℚ
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X

local instance familyComplexHasSheafify (X : TopCat.{0}) : HasSheafify (J X) C := by
  have : PreservesFilteredColimitsOfSize.{0,0} (forget C) := preservesFilteredColimitsOfSize_of_univLE.{0,0,0,0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance familyComplexPreservesFilteredColimits : PreservesFilteredColimitsOfSize.{0,0} (forget C) :=
  preservesFilteredColimitsOfSize_of_univLE.{0,0,0,0} _

local instance familyComplexHasDerived (X : TopCat.{0}) : HasDerivedCategory (ASh X) := HasDerivedCategory.standard _

private abbrev A := ambientTop
private abbrev U (q : CubicPlaneParameter) := cubicFamilyAmbientRegular q
private abbrev V (q : CubicPlaneParameter) := cubicFamilyComplement q
private abbrev W (q : CubicPlaneParameter) := cubicFamilyAmbientRegularTop q
private abbrev i (q : CubicPlaneParameter) := cubicFamilyRegularClosedInclusion q
private abbrev I := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex A
private abbrev J₀ : CochainComplex.Plus (ASh A) :=
  ⟨I, ⟨0,SingularFlasqueModel.Singular.rationalConstantInjectiveComplex_isStrictlyGE A⟩⟩
private abbrev P (q : CubicPlaneParameter) := (U q).isOpenEmbedding.sheafPullback Ab
private abbrev R (q : CubicPlaneParameter) := TopCat.Sheaf.pullback C (U q).inclusion'

local instance familyRegularRestrictionAdditive (q : CubicPlaneParameter) : (P q).Additive :=
  OpenRestriction.TopCat.openSheafRestriction_additive A (U q)

local instance familyFirstSupportAdditive (q : CubicPlaneParameter) :
    (sheafSectionsSupportedOutside A (V q)).Additive where
  map_add := by
    intro F G f g
    apply (cancel_mono (kernel.ι _)).1
    rw [Preadditive.add_comp]
    simp [sheafSectionsSupportedOutside,Preadditive.comp_add]

abbrev cubicFamilyRegularSupportComplex (q : CubicPlaneParameter) : CochainComplex.Plus (ASh (W q)) :=
  ((sheafSectionsSupportedOutside A (V q) ⋙ P q).mapCochainComplexPlus).obj J₀

private def familySupportCohomologyForgetIso (q : CubicPlaneParameter) (n : ℕ) :
    (cubicFamilyRegularSupportComplex q).obj.homology (n : ℤ) ≅
      (rationalSheafForget (W q)).obj ((R q).obj (cubicFamilyRelativeSheaf q n)) := by
  let : PreservesFiniteLimits (P q) :=
    OpenRestriction.TopCat.openSheafRestriction_preservesFiniteLimits A (U q)
  let : PreservesFiniteColimits (P q) :=
    OpenRestriction.TopCat.openSheafRestriction_preservesFiniteColimits A (U q)
  let L := ((sheafSectionsSupportedOutside A (V q)).mapHomologicalComplex (.up ℤ)).obj I
  let e := ambientSupportedCohomologySheafIsoFor (range (cubicFamilyClosedInclusion q))
    (cubicFamilyClosedInclusion_isClosedEmbedding q).isClosed_range n
  let s := ((U q).isOpenEmbedding.sheafPullbackIso C).app (cubicFamilyRelativeSheaf q n)
  exact (L.sc (n : ℤ)).mapHomologyIso (P q) ≪≫ (P q).mapIso e ≪≫ (rationalSheafForget (W q)).mapIso s.symm

variable (q : CubicPlaneParameter)
variable (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) ⊆ range (movingSectionAmbientPoint q.rows q.2))

include hJ in
private theorem familyRegularSupportCohomology_isZero (n : ℤ) (hn : n ≠ 2) :
    IsZero ((cubicFamilyRegularSupportComplex q).obj.homology n) := by
  by_cases hn₀ : 0 ≤ n
  · obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le hn₀
    exact (familySupportCohomologyForgetIso q m).isZero_iff.mpr
      ((rationalSheafForget (W q)).map_isZero (cubicFamilyRegularRelativeSheaf_isZero q hJ m (by omega)))
  · have : (cubicFamilyRegularSupportComplex q).obj.IsStrictlyGE 0 := by
      apply (CochainComplex.isStrictlyGE_iff _ 0).mpr
      intro n h
      change IsZero ((sheafSectionsSupportedOutside A (V q) ⋙ P q).obj (I.X n))
      have hI := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex_isStrictlyGE A
      exact (sheafSectionsSupportedOutside A (V q) ⋙ P q).map_isZero
        ((CochainComplex.isStrictlyGE_iff _ 0).mp hI n h)
    exact (cubicFamilyRegularSupportComplex q).obj.isZero_of_isGE 0 n (by omega)

abbrev cubicFamilyRegularAdditiveConstant : ASh (W q) :=
  (TopCat.Sheaf.pushforward Ab (i q)).obj ((constantSheaf (J (cubicFamilyRegularTop q)) Ab).obj qAb)

private def familyRegularSupportCohomologyIso :
    (cubicFamilyRegularSupportComplex q).obj.homology 2 ≅ cubicFamilyRegularAdditiveConstant q :=
  familySupportCohomologyForgetIso q 2 ≪≫
    (rationalSheafForget (W q)).mapIso (cubicFamilyRegularSupportLineIso q hJ).symm ≪≫
    (rationalSheafForgetPushforwardIso (i q)).app (constantRationalSheaf (cubicFamilyRegularTop q)) ≪≫
    (TopCat.Sheaf.pushforward Ab (i q)).mapIso (rationalSheafForgetConstantIso (cubicFamilyRegularTop q))

/-- The degree-two orientation fixes the identification of the pure regular
supported complex with the closed direct image of the additive constants. -/
def cubicFamilyRegularSupportedComplexIso :
    DerivedCategory.Plus.Q.obj (cubicFamilyRegularSupportComplex q) ≅
      (DerivedCategory.Plus.singleFunctor (ASh (W q)) 2).obj (cubicFamilyRegularAdditiveConstant q) := by
  let K := cubicFamilyRegularSupportComplex q
  let L := (DerivedCategory.Plus.Q (C := ASh (W q))).obj K
  let F := DerivedCategory.Plus.ι (C := ASh (W q))
  have hZero (n : ℤ) (hn : n ≠ 2) : IsZero ((DerivedCategory.homologyFunctor (ASh (W q)) n).obj (F.obj L)) :=
    ((DerivedCategory.homologyFunctorFactors (ASh (W q)) n).app K.obj).isZero_iff.mpr (familyRegularSupportCohomology_isZero q hJ n hn)
  let : L.IsGE 2 := (L.isGE_ι_obj_iff 2).1 ((DerivedCategory.isGE_iff (F.obj L) 2).2 (fun n hn => hZero n (by omega)))
  let : L.IsLE 2 := (L.isLE_ι_obj_iff 2).1 ((DerivedCategory.isLE_iff (F.obj L) 2).2 (fun n hn => hZero n (by omega)))
  exact pureDerivedIso L 2 ≪≫ (DerivedCategory.Plus.singleFunctor (ASh (W q)) 2).mapIso
    (((DerivedCategory.homologyFunctorFactors (ASh (W q)) 2).app K.obj) ≪≫ familyRegularSupportCohomologyIso q hJ)

#print axioms cubicFamilyRegularSupportedComplexIso

end

end MumfordUpstream.CubicAmbientTopology
