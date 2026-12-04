import MumfordUpstream.GaussianOpenBettiProjection
import MumfordUpstream.GaussianWeierstrassMarkedResolution
import MumfordUpstream.RationalFiniteCochainTransfer
import OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible

/-! Descent of ordinary rational Betti classes along the actual finite
Gaussian map, including points with repeated roots. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Mumford.Cubic
open MumfordUpstream.GaussianWeierstrassPointQuotient
open MumfordUpstream.GaussianWeierstrassGraphComparison
open MumfordUpstream.RationalFiniteCochainTransfer MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped BigOperators

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev H (X : TopCat.{0}) (n : ℕ) := Basic.singularCohomology Q X n
private abbrev pull {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :=
  Functor.singularCohomologyPullback Q f n

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev S := gaussianOrderedTop p
private abbrev W := gaussianWeierstrassTop p
private abbrev q := gaussianWeierstrassTopMap p
private abbrev r (g : OrderedRotations) : S p ⟶ S p := TopCat.ofHom (gaussianRotation p g)

private theorem hrot (g : OrderedRotations) : r p g ≫ q p = q p := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  exact gaussianRotation_descends p g

include hp in
private theorem gaussianOpenTopologies :
    MetrizableSpace (S p) ∧ MetrizableSpace (W p) ∧
      StronglyLocallyContractibleSpace (S p) ∧ StronglyLocallyContractibleSpace (W p) := by
  obtain ⟨D, Y, _, _, _, u, v, _, _, _, hu, hv, _⟩ := exists_gaussianMarkedResolvedComparison p hp
  let : IsOpenImmersion u.left := hu
  let : IsOpenImmersion v.left := hv
  let : StronglyLocallyContractibleSpace D.analyticSpace :=
    ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace D.analyticModel D.analyticSpace
  let : StronglyLocallyContractibleSpace Y.analyticSpace :=
    ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace Y.analyticModel Y.analyticSpace
  let hu₀ := schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion u
  let hv₀ := schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion v
  exact ⟨hu₀.isEmbedding.metrizableSpace, hv₀.isEmbedding.metrizableSpace,
    hu₀.stronglyLocallyContractibleSpace, hv₀.stronglyLocallyContractibleSpace⟩

private theorem rotationOnSheaf_eq (g : OrderedRotations) :
    gaussianRotationOnSheaf p g = mapOverLC (r p g) (q p) (q p) (hrot p g) := by
  refine eq_mapOverLC_of_apply (r p g) (q p) (q p) (hrot p g) (gaussianRotationOnSheaf p g) ?_
  intro V a x
  have hv := mapOverOpen_apply (r p g) (q p) (q p) (hrot p g) V x
  exact (gaussianRotationOnSheaf_apply p g V a x).trans
    (congrArg a (Subtype.ext hv.symm))

include hp in
/-- Rational classes invariant under every actual Gaussian rotation and
permutation descend along the full finite quotient chart. -/
theorem exists_gaussianSingularPullback_of_invariant (n : ℕ) (a : H (S p) n)
    (ha : ∀ g, pull (r p g) n a = a) :
    ∃ b : H (W p) n, pull (q p) n b = a := by
  obtain ⟨hM₁, hM₂, hL₁, hL₂⟩ := gaussianOpenTopologies p hp
  let : MetrizableSpace (S p) := hM₁
  let : MetrizableSpace (W p) := hM₂
  let : StronglyLocallyContractibleSpace (S p) := hL₁
  let : StronglyLocallyContractibleSpace (W p) := hL₂
  let : LocallyPathConnectedSpace (S p) := inferInstance
  let : LocallyPathConnectedSpace (W p) := inferInstance
  let : T2Space (S p) := inferInstance
  have htrace : gaussianSheafTrace p ≫ Mumford.CurveConstantExtension.lcRestriction (q p) =
      ∑ g : OrderedRotations, mapOverLC (r p g) (q p) (q p) (hrot p g) := by
    rw [← gaussianSheafUnit_eq_lcRestriction, gaussianSheafTrace_unit]
    exact Finset.sum_congr rfl (fun g _ => rotationOnSheaf_eq p g)
  exact exists_singular_global_pullback_of_invariant (q p)
    (gaussianWeierstrassTopMap_proper p).isClosedMap (gaussianWeierstrassTopMap_finiteFibres p)
    (r p) (hrot p) (gaussianSheafTrace p) htrace n a ha

#print axioms exists_gaussianSingularPullback_of_invariant

end

end MumfordUpstream.GaussianWeierstrassScheme
