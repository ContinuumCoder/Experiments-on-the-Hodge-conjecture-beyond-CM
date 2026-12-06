import MumfordUpstream.PuncturedPlaneLocalSystem
import MumfordUpstream.FiberSectionGerm
import Mumford.CurveLerayDegree
import Mumford.CurveSheafLifting
import Mumford.LocalSystemKernel
import MumfordUpstream.FiniteCoverLocalSystem

/-! # Geometric fiber restriction over the punctured affine line -/

namespace Mumford.LerayOnPuncturedPlane

open CategoryTheory TopologicalSpace
open Mumford.AffinePunctureCover Mumford.DeligneIntersectionComplex
open Mumford.CurveAffineVanishing Mumford.CurveLerayDegree
open Mumford.CurveSheafLifting Mumford.SimplyConnectedLocalSheaf
open Mumford.CurveFiberStalk Mumford.FiberBettiStalk Mumford.FiberSectionGerm Mumford.LerayFiberRestriction
open Mumford.PuncturedPlaneLocalSystem
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private abbrev Coeff := ModuleCat.{0} ℚ

local instance (B : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology B) Coeff := by
  have : CategoryTheory.Limits.PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    CategoryTheory.Limits.preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (B : TopCat.{0}) : HasDerivedCategory (RationalSheaves B) :=
  HasDerivedCategory.standard _

local instance (B : TopCat.{0}) : CategoryTheory.Limits.HasFiniteBiproducts (RationalSheaves B) :=
  Abelian.hasFiniteBiproducts

variable {ι : Type} [Finite ι] (P : Punctures ι)

private abbrev S := TopCat.of (puncturedPlane P)

/-- The degree-one Leray term for the actual fourth direct image has image
exactly the kernel of restriction to a geometric fiber over this affine
base. -/
theorem degreeOne_range_eq_fiberKernel {X : TopCat.{0}} (f : X ⟶ S P)
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (I : InjectiveResolution (constantRationalSheaf X)) (s : S P)
    (hChart : ∀ (t : S P) (V : Opens (S P)), t ∈ V → ∃ (U : Opens (S P)), t ∈ U ∧ U ≤ V ∧
      _root_.IsPreconnected (U : Set (S P)) ∧ ∀ y (hy : y ∈ U), Nonempty (ProductChart f y U hy))
    (hConnected : ∀ (t : S P) (V : Opens (S P)), t ∈ V → ∃ (U : Opens (S P)), t ∈ U ∧ U ≤ V ∧
      Nonempty (ConnectedProductChart f U)) :
    let h := lowerTail_isZero_of_productCharts P f I hChart
    LinearMap.range (degreeOneToBetti f I s h.1 h.2) =
      (Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) (fiberInclusion f s) 5).hom.ker := by
  let h := lowerTail_isZero_of_productCharts P f I hChart
  let : PathConnectedSpace (S P) := puncturedPlane_pathConnected P
  exact degreeOneToBetti_range_eq_fiberKernel_of_connectedProductCharts f I s h.1 h.2
    (fun t V ht => by
      obtain ⟨U, htU, hUV, _, hC⟩ := hChart t V ht
      exact ⟨U, htU, hUV, hC t htU⟩) hConnected

/-- The same rational comparison in any total degree at least two.
Taking (n=3) gives the geometric restriction kernel used for the
horizontal-divisor corrections. -/
def degreeOneEquivFiberKernelAt {X : TopCat.{0}} (f : X ⟶ S P)
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (I : InjectiveResolution (constantRationalSheaf X)) (s : S P) (n : ℕ) (hn : 2 ≤ n)
    (hChart : ∀ (t : S P) (V : Opens (S P)), t ∈ V → ∃ (U : Opens (S P)), t ∈ U ∧ U ≤ V ∧
      _root_.IsPreconnected (U : Set (S P)) ∧ ∀ y (hy : y ∈ U), Nonempty (ProductChart f y U hy))
    (hConnected : ∀ (t : S P) (V : Opens (S P)), t ∈ V → ∃ (U : Opens (S P)), t ∈ U ∧ U ≤ V ∧
      Nonempty (ConnectedProductChart f U)) :
    rationalSheafCohomology (S P) 1 (directImageSheafAt f ((n : ℤ) - 1)) ≃ₗ[ℚ]
      (Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) (fiberInclusion f s) n).hom.ker := by
  let : PathConnectedSpace (S P) := puncturedPlane_pathConnected P
  have h := lowerTailAt_isZero_of_dimensionOne f n hn (fun q _ p hp =>
    sheafCohomology_isZero_of_ge_two P _ (Mumford.FiberLocalSystem.directImage_hasLocalGermBasis f I q hChart) p hp)
  have hb (t : S P) (V : Opens (S P)) (ht : t ∈ V) :
      ∃ (U : Opens (S P)) (htU : t ∈ U), U ≤ V ∧ Nonempty (ProductChart f t U htU) := by
    obtain ⟨U, htU, hUV, _, hC⟩ := hChart t V ht
    exact ⟨U, htU, hUV, hC t htU⟩
  let m := firstStepToBetti f I n s
  let e := LinearEquiv.ofInjective m.hom (firstStepToBetti_injective f I n s)
  have hm := firstStepToBetti_range_eq_fiberKernel f I n s (hb s) (upperSheaf_germ_injective f I n s hb hConnected)
  exact (degreeOneLowerIso f n h.1 h.2).toLinearEquiv.trans
    (e.trans (LinearEquiv.ofEq _ _ hm))

/-- An epimorphism whose kernel is a local system induces a surjection of
ordinary degree-one cohomology over the punctured base. -/
theorem sheafCohomologyMap_one_surjective {F G : RationalSheaves (S P)} (u : F ⟶ G)
    [Epi u] (hk : HasLocalGermBasis (CategoryTheory.Limits.kernel u)) :
    Function.Surjective (sheafCohomologyMap u 1).hom :=
  sheafCohomologyMap_surjective_of_kernel_vanishes u 1
    (sheafCohomology_isZero_of_ge_two P _ hk 2 (by decide))

/-- On the affine base any epimorphism between rational local systems
induces a surjection on degree-one sheaf cohomology. -/
theorem sheafCohomologyMap_one_surjective_of_localSystems {F G : RationalSheaves (S P)} (u : F ⟶ G)
    [Epi u] (hF : HasLocalGermBasis F) (hG : HasLocalGermBasis G) :
    Function.Surjective (sheafCohomologyMap u 1).hom := by
  let : LocallyConnectedSpace (S P) := (puncturedPlane_isOpen P).locallyConnectedSpace
  exact sheafCohomologyMap_one_surjective P u (Mumford.LocalSystemKernel.kernel_hasLocalGermBasis u hF hG)

/-- A family of genuine covering spaces that maps onto a local system
by its rational direct images already maps onto its degree-one cohomology. -/
theorem sheafCohomologyMap_one_surjective_from_coverings {κ : Type} [Fintype κ]
    {E : κ → TopCat.{0}} (f : ∀ i, E i ⟶ S P) (hf : ∀ i, IsCoveringMap (f i))
    {G : RationalSheaves (S P)} (hG : HasLocalGermBasis G)
    (u : (⨁ fun i => (rationalSheafPushforward (f i)).obj (constantRationalSheaf (E i))) ⟶ G)
    [Epi u] : Function.Surjective (sheafCohomologyMap u 1).hom := by
  let : LocallyConnectedSpace (S P) := (puncturedPlane_isOpen P).locallyConnectedSpace
  exact sheafCohomologyMap_one_surjective_of_localSystems P u
    (Mumford.LocalSystemKernel.biproduct_hasLocalGermBasis _ (fun i =>
      MumfordUpstream.FiniteCoverLocalSystem.pushforwardConstant_hasLocalGermBasis (f i) (hf i))) hG

#print axioms degreeOne_range_eq_fiberKernel
#print axioms degreeOneEquivFiberKernelAt
#print axioms sheafCohomologyMap_one_surjective
#print axioms sheafCohomologyMap_one_surjective_of_localSystems
#print axioms sheafCohomologyMap_one_surjective_from_coverings

end

end Mumford.LerayOnPuncturedPlane
