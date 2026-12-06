import MumfordUpstream.CurveConstantExtension
import MumfordUpstream.RationalBettiOpenRestriction

/-! First cohomology detects no defect when the ordinary constants extend
uniquely across the complement. -/

namespace MumfordUpstream.ConnectedOpenBetti

open CategoryTheory Limits TopologicalSpace
open Mumford.CurveCompactImage Mumford.CurveConstantExtension Mumford.DerivedOpenSupport
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.RationalBettiOpenRestriction
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev Coeff := ModuleCat.{0} ℚ

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) :=
  HasDerivedCategory.standard _
local instance : HasDerivedCategory Coeff := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (rationalGlobalSections X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Coeff).isRightAdjoint
local instance (X : TopCat.{0}) : (rationalGlobalSections X).Additive :=
  Functor.additive_of_preserves_binary_products _

theorem firstSheafRestriction_injective {U X : TopCat.{0}} (j : U ⟶ X)
    (hj : Topology.IsOpenEmbedding j) (hconn : HasConnectedPreimageBasis j) :
    Function.Injective (restrictCohomology j hj 1).hom := by
  let K := rationalSupportSheafComplex j
  let : K.IsGE 2 := support_isGE_two_of_degreeZeroIso j
    (derivedRestriction_degreeZero_isIso j hj (constantSheafRestriction_isIso j hconn))
  have hG : ((derivedRationalGlobalSections X).obj K).IsGE 2 :=
    rightDerivedFunctorPlus_isGE_of_isGE (rationalGlobalSections X) K 2
  let hIso := supportHypercohomologyIso j hj 1
  have hZero : IsZero (rationalCohomologyWithSupport j hj 1) :=
    (DerivedCategory.Plus.isZero_homology_of_isGE
      ((derivedRationalGlobalSections X).obj K) 2 1 (by decide)).of_iso hIso.symm
  have hz : forgetSupportCohomology j hj 1 = 0 := hZero.eq_of_src _ _
  have he := forgetSupport_range_eq_ker_restrict j hj 1
  rw [hz, ModuleCat.hom_zero, LinearMap.range_zero] at he
  exact LinearMap.ker_eq_bot.mp he.symm

/-- Connected intersections with arbitrarily small neighborhoods imply
injectivity of the first Betti restriction to the actual open subspace. -/
theorem firstBettiRestriction_injective_of_connectedBasis {X : TopCat.{0}}
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (I : InjectiveResolution (constantRationalSheaf X))
    (U : Opens X) (hconn : HasConnectedPreimageBasis U.inclusion') :
    Function.Injective (Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) U.inclusion' 1).hom := by
  let e := (compactBettiSheafIso I 1).hom
  let r := restrictCohomology U.inclusion' U.isOpenEmbedding 1
  let j := Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) U.inclusion' 1
  let c := (openBettiSheafIso I U 1).hom
  have h := compactBettiSheafIso_restrict I U 1
  intro a b hab
  apply (ConcreteCategory.bijective_of_isIso e).injective
  apply firstSheafRestriction_injective U.inclusion' U.isOpenEmbedding hconn
  change (e ≫ r) a = (e ≫ r) b
  change e ≫ r = j ≫ c at h
  rw [h, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  exact congrArg c hab

#print axioms firstBettiRestriction_injective_of_connectedBasis

end

end MumfordUpstream.ConnectedOpenBetti
