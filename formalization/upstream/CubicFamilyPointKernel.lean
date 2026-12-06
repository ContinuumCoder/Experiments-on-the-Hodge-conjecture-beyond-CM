import MumfordUpstream.CubicFamilyRelativePurity
import Mumford.AmbientSupportTruncation

/-! The actual rational supported complex of the moving cubic has its
degree-six boundary sheaf supported on the two singular sections. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits Set TopologicalSpace Topology
open Mumford.CubicPlaneConfiguration Mumford.DeligneIntersectionComplex
open Mumford.DerivedOpenSupport Mumford.RationalCoefficientSheaves
open MumfordUpstream.CubicAmbientSeparation MumfordUpstream.CubicRelativePurity MumfordUpstream.RelativeCohomologyComparison
open MumfordUpstream.DerivedExactTruncation MumfordUpstream.LocalSupportInjective
open MumfordUpstream.RationalTopologicalDirectImage
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev QMod := ModuleCat.{0} ℚ
private abbrev UQ : QMod ⥤ Ab := forget₂ _ _
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab
local instance pointRationalHasDerived (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance additiveHasDerived (X : TopCat.{0}) : HasDerivedCategory (ASh X) := HasDerivedCategory.standard _
local instance familyPointAmbientAdditiveDerived : HasDerivedCategory (ASh ambientTop) := HasDerivedCategory.standard _
local instance familyPointAmbientRationalDerived : HasDerivedCategory (RationalSheaves ambientTop) := HasDerivedCategory.standard _
local instance moduleHasDerived : HasDerivedCategory QMod := HasDerivedCategory.standard _
local instance pointAddPushforwardAdditive {Y X : TopCat.{0}} (j : Y ⟶ X) :
    (TopCat.Sheaf.pushforward Ab j).Additive where
  map_add := by intros; rfl

def cubicFamilyComplement (q : CubicPlaneParameter) : Opens ambientTop :=
  ⟨(range (cubicFamilyClosedInclusion q))ᶜ, (cubicFamilyClosedInclusion_isClosedEmbedding q).isClosed_range.isOpen_compl⟩

abbrev cubicFamilyComplementInclusion (q : CubicPlaneParameter) := (cubicFamilyComplement q).inclusion'

theorem cubicFamilyComplementInclusion_isOpenEmbedding (q : CubicPlaneParameter) :
    IsOpenEmbedding (cubicFamilyComplementInclusion q) := (cubicFamilyComplement q).isOpenEmbedding

private abbrev P (q : CubicPlaneParameter) (n : ℕ) := relativeCohomologyPresheaf (ModuleCat.of ℚ ℚ) ambientTop
  (cubicFamilyComplement q : Set ambientTop) n

/-- The actual native rational point group is the relative singular
cohomology germ of the same complement, viewed as an additive group. -/
def cubicFamilyComplementPoint_relativeStalkIso (q : CubicPlaneParameter) (n : ℕ) (hn : 1 < n) (x : ambientTop) :
    UQ.obj (ambientComplementPoint (cubicFamilyComplementInclusion q) n x) ≅ UQ.obj ((P q n).stalk x) := by
  let : T2Space ambientTop := compactAmbient_t2Space
  let : ∀ V : Opens ambientTop, ParacompactSpace V := compactAmbient_open_paracompact
  let U := cubicFamilyComplement q
  let j := U.inclusion'
  let : (TopCat.Sheaf.pushforward Ab j).Additive := ⟨by intros; rfl⟩
  let S := range (cubicFamilyClosedInclusion q)
  let hS := (cubicFamilyClosedInclusion_isClosedEmbedding q).isClosed_range
  let F := rationalSheafForget ambientTop
  let : F.Additive := ⟨by intros; rfl⟩
  let : F.IsRightAdjoint := rationalSheafForgetRightAdjoint ambientTop
  let : F.IsLeftAdjoint := rationalSheafForgetLeftAdjoint ambientTop
  let R := untruncatedDeligneComplex j
  let p := (TopCat.Sheaf.pushforward Ab j).rightDerivedFunctorPlus
  let H := DerivedCategory.Plus.homologyFunctor (ASh ambientTop) ((n : ℤ) - 1)
  let G := TopCat.Sheaf.forget Ab ambientTop ⋙ TopCat.Presheaf.stalkFunctor Ab x
  have hn' : (1 : ℤ) < n := by exact_mod_cast hn
  let e := (rationalSheafForgetDerivedPushforwardIso j).app (constantRationalComplex _) ≪≫
    p.mapIso (rightDerivedSingleTransport (rationalSheafForget _) (rationalSheafForgetConstantIso _) 0)
  let esh := (exactDerivedCohomologyIso F R ((n : ℤ)-1)).symm ≪≫ H.mapIso e ≪≫
    additiveDirectImageToInjectiveSupportIso ambientTop U n hn' ≪≫
    injectiveSupportCohomologySheafIsoRelative ambientTop compactAmbient_contractibleOpenBasis S hS n
  exact rationalStalkForgetIso x _ ≪≫ G.mapIso esh ≪≫ supportRelativeStalkIso ambientTop S n x

theorem cubicFamilyComplementPoint_six_isZero_off_sections (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) ⊆ range (movingSectionAmbientPoint q.rows q.2))
    (x : ambientTop) (hx : x ∉ range (movingSectionAmbientPoint q.rows q.2)) :
    IsZero (ambientComplementPoint (cubicFamilyComplementInclusion q) 6 x) := by
  by_cases hZ : x ∈ cubicAnalyticLocus (coefficients q.rows q.2)
  · let a : CubicFamilyFibre q := ⟨x,hZ⟩
    have hz : IsZero ((P q 6).stalk x) :=
      cubicFamilyRelativeCohomologyStalk_isZero q a (fun h => hx (hJ h)) 6 (by decide)
    have h := (cubicFamilyComplementPoint_relativeStalkIso q 6 (by decide) x).isZero_iff.mpr (UQ.map_isZero hz)
    exact (IsZero.iff_id_eq_zero _).2 (UQ.map_injective (h.eq_of_src _ _))
  · let y : cubicFamilyComplement q := ⟨x,fun hz => hZ (cubicFamilyClosedInclusion_range q ▸ hz)⟩
    exact ambientComplementPoint_isZero_over_open _ (cubicFamilyComplementInclusion_isOpenEmbedding q) 6 (by decide) y

/-- The actual degree-six point kernel of each moving cubic is the
hypercohomology of its lower supported truncation. -/
def cubicFamilySupportTruncationPointKernelEquiv (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) ⊆ range (movingSectionAmbientPoint q.rows q.2)) :
    (rationalHypercohomology ambientTop 6).obj (rationalSupportTruncation (cubicFamilyComplementInclusion q) 6) ≃ₗ[ℚ]
      (LinearMap.pi fun j => (supportCohomologyToAmbientPoint (cubicFamilyComplementInclusion q)
        (cubicFamilyComplementInclusion_isOpenEmbedding q) 6 (by decide) (movingSectionAmbientPoint q.rows q.2 j)).hom).ker :=
  supportTruncationPointKernelEquiv _ (cubicFamilyComplementInclusion_isOpenEmbedding q) 6 (by decide)
    (movingSectionAmbientPoint q.rows q.2) (cubicFamilyComplementPoint_six_isZero_off_sections q hJ)

#print axioms cubicFamilyComplementPoint_relativeStalkIso
#print axioms cubicFamilySupportTruncationPointKernelEquiv

end

end MumfordUpstream.CubicAmbientTopology
