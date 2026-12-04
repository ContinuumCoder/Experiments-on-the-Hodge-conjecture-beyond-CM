import Mumford.AffinePunctureCover
import Mumford.AffineSheafMayerVietoris
import Mumford.CurveAffineVanishing
import MumfordUpstream.FiberLocalSystem
import MumfordUpstream.RestrictedRationalSections

/-!
# The affine bounds on the punctured-plane model

The slit cover and the actual derived section sequence give the
cohomological-dimension-one bound for rational local systems. The final
statement applies it to the two lower-tail groups in the degree-five
Leray calculation.
-/

namespace Mumford.PuncturedPlaneLocalSystem

open CategoryTheory Limits TopologicalSpace
open Mumford.AffinePunctureCover Mumford.AffineSheafMayerVietoris
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveAffineVanishing
open Mumford.RestrictedRationalSections Mumford.SimplyConnectedLocalSheaf
open Mumford.FiberBettiStalk Mumford.FiberLocalSystem
open OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

private abbrev Coeff := ModuleCat.{0} ℚ

local instance (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _

variable {ι : Type} [Finite ι] (P : Punctures ι)

private abbrev S := TopCat.of (puncturedPlane P)

/-- Rational local systems on the explicit punctured plane have zero
ordinary derived sheaf cohomology in degrees at least two. -/
theorem sheafCohomology_isZero_of_ge_two (F : RationalSheaves (S P)) (hF : HasLocalGermBasis F)
    (n : ℤ) (hn : 2 ≤ n) : IsZero (rationalSheafCohomology (S P) n F) := by
  have hn' : 0 ≤ n := by omega
  rw [← Int.toNat_of_nonneg hn']
  let I := injectiveResolution F
  let U := slitOpen P
  let V := iSup (stripOpen P)
  have hfl (j : ℕ) : TopCat.Sheaf.IsFlasque (I.cocomplex.X j) := by
    let : Injective (I.cocomplex.X j) := I.injective j
    exact Mumford.RationalOpenCochainComparison.injective_isFlasque _
  have hpos (W : Opens (S P)) (hW : ContractibleSpace W) (k : ℕ) (hk : k ≠ 0) :
      (sectionComplex I.cocomplex W).ExactAt k := by
    let : StronglyLocallyContractibleSpace (ℝ × ℝ) :=
      StronglyLocallyContractibleSpace.of_bases (fun x => Metric.nhds_basis_ball)
        (fun x r hr => (convex_ball x r).contractibleSpace ⟨x, Metric.mem_ball_self hr⟩)
    let : StronglyLocallyContractibleSpace (S P) := (puncturedPlane_isOpen P).stronglyLocallyContractibleSpace
    let : ContractibleSpace W := hW
    let : SimplyConnectedSpace W := SimplyConnectedSpace.ofContractible W
    let : LocallyPathConnectedSpace W := W.isOpen.locallyPathConnectedSpace
    let : StronglyLocallyContractibleSpace W := W.isOpen.stronglyLocallyContractibleSpace
    let e := constantIso ((restrict W).obj F) (restrict_hasLocalGermCharts W F hF)
    exact sectionComplex_exactAt_of_constantRestriction W I _ e k hk
  have hU : (sectionComplex I.cocomplex U).ExactAt n.toNat :=
    hpos U (slitOpen_contractible P) n.toNat (by omega)
  have hV : (sectionComplex I.cocomplex V).ExactAt n.toNat :=
    sectionComplex_disjointUnion_exactAt I.cocomplex (stripOpen P) (stripOpen_pairwise_disjoint P)
      n.toNat (fun j => hpos _ (stripOpen_contractible P j) n.toNat (by omega))
  have hUV : (sectionComplex I.cocomplex (U ⊓ V)).ExactAt (n.toNat - 1) := by
    change (sectionComplex I.cocomplex (slitOpen P ⊓ iSup (stripOpen P))).ExactAt _
    rw [slitOpen_inf_strips P]
    exact sectionComplex_disjointUnion_exactAt I.cocomplex (overlapOpen P) (overlapOpen_pairwise_disjoint P)
      (n.toNat - 1) (fun j => hpos _ (overlapOpen_contractible P j) (n.toNat - 1) (by omega))
  have hsucc : n.toNat - 1 + 1 = n.toNat := by omega
  have h := sectionComplex_union_exactAt_succ I.cocomplex U V hfl (n.toNat - 1)
    (hsucc.symm ▸ hU) (hsucc.symm ▸ hV) hUV
  rw [hsucc, show U ⊔ V = ⊤ from slitOpen_sup_strips P] at h
  exact h.isZero_homology.of_iso (topSectionHomologyIso I n.toNat)

/-- The higher direct image of the constant rational sheaf has the two
affine hypercohomology vanishings used in the manuscript's Leray step,
for the punctured-plane base with the supplied product charts. -/
theorem lowerTail_isZero_of_productCharts {X : TopCat.{0}} (f : X ⟶ S P)
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (I : InjectiveResolution (constantRationalSheaf X))
    (hChart : ∀ (t : S P) (V : Opens (S P)), t ∈ V → ∃ (U : Opens (S P)), t ∈ U ∧ U ≤ V ∧
      _root_.IsPreconnected (U : Set (S P)) ∧ ∀ y (hy : y ∈ U), Nonempty (ProductChart f y U hy)) :
    IsZero ((rationalHypercohomology (S P) 5).obj (lowerDirectImageTail f)) ∧
      IsZero ((rationalHypercohomology (S P) 6).obj (lowerDirectImageTail f)) :=
  lowerTail_isZero_of_dimensionOne f (fun q _ p hp =>
    sheafCohomology_isZero_of_ge_two P _ (directImage_hasLocalGermBasis f I q hChart) p hp)

#print axioms sheafCohomology_isZero_of_ge_two
#print axioms lowerTail_isZero_of_productCharts

end

end Mumford.PuncturedPlaneLocalSystem
