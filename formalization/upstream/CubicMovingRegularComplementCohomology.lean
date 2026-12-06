import MumfordUpstream.CubicFamilyPointKernel
import MumfordUpstream.CubicFamilySupportLine
import MumfordUpstream.CubicRelativeSupportNormalization
import MumfordUpstream.RationalCoefficientFullFaithfulness

/-! The higher direct images of the constants on the complement vanish
after removing the actual marked singular points of the moving cubic. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open Mumford.CubicPlaneConfiguration Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open Mumford.RationalCoefficientSheaves
open MumfordUpstream.DerivedExactTruncation MumfordUpstream.RationalTopologicalDirectImage
open MumfordUpstream.CubicAmbientSeparation MumfordUpstream.CubicRelativeSupportNormalization
open MumfordUpstream.CubicRelativePurity MumfordUpstream.LocalSupportInjective
open MumfordUpstream.RationalCoefficientFullFaithfulness

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private abbrev C := ModuleCat.{0} ℚ
private abbrev UQ : C ⥤ AddCommGrpCat.{0} := forget₂ _ _
private abbrev X := ambientTop
private abbrev W (q : CubicPlaneParameter) := cubicFamilyAmbientRegularTop q
private abbrev j (q : CubicPlaneParameter) := (cubicFamilyAmbientRegular q).inclusion'
private abbrev R (q : CubicPlaneParameter) := TopCat.Sheaf.pullback C (j q)
private abbrev M (q : CubicPlaneParameter) := untruncatedDeligneComplex (cubicFamilyComplementInclusion q)

local instance movingRegularComplementAmbientDerived : HasDerivedCategory (RationalSheaves X) :=
  HasDerivedCategory.standard _
local instance movingRegularComplementAdditiveAmbientDerived :
    HasDerivedCategory (X.Sheaf AddCommGrpCat.{0}) :=
  HasDerivedCategory.standard _
local instance movingRegularComplementAdditiveDerived (Y : TopCat.{0}) :
    HasDerivedCategory (Y.Sheaf AddCommGrpCat.{0}) :=
  HasDerivedCategory.standard _
local instance movingRegularComplementRegularDerived (q : CubicPlaneParameter) :
    HasDerivedCategory (RationalSheaves (W q)) := HasDerivedCategory.standard _

local instance movingRegularComplementAdditive (q : CubicPlaneParameter) : (R q).Additive := by
  let : (TopCat.Sheaf.pushforward C (j q)).Additive := ⟨by intros; rfl⟩
  exact (TopCat.Sheaf.pullbackPushforwardAdjunction C (j q)).left_adjoint_additive

/-- The ordinary direct image of the rational constants on the entire
complement, restricted to the ambient open of the regular cubic. -/
def movingRegularComplementDirectImage (q : CubicPlaneParameter) : DerivedCategory.Plus (RationalSheaves (W q)) :=
  (R q).rightDerivedFunctorPlus.obj (M q)

private def ambientComplementHOneRelativeIso (q : CubicPlaneParameter) :
    (DerivedCategory.Plus.homologyFunctor (RationalSheaves X) 1).obj (M q) ≅
      cubicFamilyRelativeSheaf q 2 := by
  let S := range (cubicFamilyClosedInclusion q)
  let hS := (cubicFamilyClosedInclusion_isClosedEmbedding q).isClosed_range
  let U := cubicFamilyComplement q
  let k := U.inclusion'
  let A := AddCommGrpCat.{0}
  let : HasDerivedCategory (RationalSheaves ((Opens.toTopCat X).obj U)) := HasDerivedCategory.standard _
  let : HasDerivedCategory (((Opens.toTopCat X).obj U).Sheaf A) := HasDerivedCategory.standard _
  let F := rationalSheafForget X
  let : F.Additive := ⟨by intros; rfl⟩
  let : F.IsRightAdjoint := rationalSheafForgetRightAdjoint X
  let : F.IsLeftAdjoint := rationalSheafForgetLeftAdjoint X
  let : (TopCat.Sheaf.pushforward A k).Additive := ⟨by intros; rfl⟩
  let P := (TopCat.Sheaf.pushforward A k).rightDerivedFunctorPlus
  let H := DerivedCategory.Plus.homologyFunctor (X.Sheaf A) 1
  let e := (rationalSheafForgetDerivedPushforwardIso k).app (constantRationalComplex _) ≪≫
    P.mapIso (rightDerivedSingleTransport (rationalSheafForget _) (rationalSheafForgetConstantIso _) 0)
  exact (rationalSheafForget_fullyFaithful X).preimageIso
    ((exactDerivedCohomologyIso F (M q) 1).symm ≪≫ H.mapIso e ≪≫
      additiveDirectImageToInjectiveSupportIso X U 2 (by decide) ≪≫ ambientSupportedCohomologySheafIsoFor S hS 2)

/-- The first cohomology sheaf of the ordinary complement comparison
is the closed direct image of the constants on the regular divisor. The
isomorphism uses the actual relative boundary and chosen complex normal orientation. -/
def movingRegularComplementHOneNormalLine (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) ⊆ range (movingSectionAmbientPoint q.rows q.2)) :
    (DerivedCategory.Plus.homologyFunctor (RationalSheaves (W q)) 1).obj
        (movingRegularComplementDirectImage q) ≅
      (rationalSheafPushforward (cubicFamilyRegularClosedInclusion q)).obj
        (constantRationalSheaf (cubicFamilyRegularTop q)) := by
  let : PreservesFiniteLimits (R q) := (rationalPullback_exact (j q)).1
  let : PreservesFiniteColimits (R q) := (rationalPullback_exact (j q)).2
  exact exactDerivedCohomologyIso (R q) (M q) 1 ≪≫
    (R q).mapIso (ambientComplementHOneRelativeIso q) ≪≫ (cubicFamilyRegularSupportLineIso q hJ).symm

private theorem higherDirectImage_stalk_isZero (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) ⊆ range (movingSectionAmbientPoint q.rows q.2))
    (x : W q) (n : ℤ) (hn : 1 < n) :
    IsZero (ambientComplementPoint (cubicFamilyComplementInclusion q) (n + 1) (j q x)) := by
  obtain ⟨m,hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n + 1 by omega)
  have hm₁ : 1 < m := by omega
  have hm₂ : m ≠ 2 := by omega
  let F := cubicFamilyRelativeSheaf q m
  have hR : IsZero ((R q).obj F) := cubicFamilyRegularRelativeSheaf_isZero q hJ m hm₂
  let e := (stalkRationalPullbackIso (j q) x).app F
  have hF : IsZero ((rationalStalkFunctor (j q x)).obj F) :=
    e.isZero_iff.mpr ((TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mp hR x)
  let b := cubicFamilyRelativeSheafStalkIso q m (j q x)
  have hB : IsZero _ := b.isZero_iff.mp hF
  let c := cubicFamilyComplementPoint_relativeStalkIso q m hm₁ (j q x)
  have hC : IsZero _ := c.isZero_iff.mpr (UQ.map_isZero hB)
  rw [hm]
  exact (IsZero.iff_id_eq_zero _).2 (UQ.map_injective (hC.eq_of_src _ _))

/-- On the punctured regular ambient the complement direct image has
cohomology only through degree one. -/
theorem movingRegularComplementDirectImage_isLE_one (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) ⊆ range (movingSectionAmbientPoint q.rows q.2)) :
    (movingRegularComplementDirectImage q).IsLE 1 := by
  let K := movingRegularComplementDirectImage q
  let : PreservesFiniteLimits (R q) := (rationalPullback_exact (j q)).1
  let : PreservesFiniteColimits (R q) := (rationalPullback_exact (j q)).2
  apply (K.isLE_ι_obj_iff 1).1
  apply (DerivedCategory.isLE_iff _ _).2
  intro n hn
  let F := (DerivedCategory.Plus.homologyFunctor (RationalSheaves X) n).obj (M q)
  apply (exactDerivedCohomologyIso (R q) (M q) n).isZero_iff.mpr
  apply (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mpr
  intro x
  apply ((stalkRationalPullbackIso (j q) x).app F).isZero_iff.mp
  have hz := higherDirectImage_stalk_isZero q hJ x n hn
  simpa only [ambientComplementPoint,add_sub_cancel_right] using hz

#print axioms movingRegularComplementDirectImage_isLE_one
#print axioms movingRegularComplementHOneNormalLine

end
end MumfordUpstream.CubicAmbientTopology
