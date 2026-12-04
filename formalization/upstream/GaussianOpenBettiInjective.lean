import MumfordUpstream.RationalFinitePullbackInjective
import MumfordUpstream.GaussianCompactOpenOddTrace
import OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible

/-! A compact class whose pullback is odd on the ordered open has an
odd restriction on the actual Weierstrass quotient. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Mumford.Cubic
open MumfordUpstream.GaussianWeierstrassPointQuotient
open MumfordUpstream.GaussianWeierstrassGraphComparison
open MumfordUpstream.RationalFiniteCochainTransfer MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev H (X : TopCat.{0}) (n : ℕ) := Basic.singularCohomology Q X n
private abbrev pull {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :=
  Functor.singularCohomologyPullback Q f n

private theorem pull_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (a : H Z n) :
    pull f n (pull g n a) = pull (f ≫ g) n a :=
  (ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_comp Q f g n) a).symm

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev S := gaussianOrderedTop p
private abbrev W := gaussianWeierstrassTop p
private abbrev q := gaussianWeierstrassTopMap p
private abbrev sign := schemeComplexPointsFunctor.map (gaussianWeierstrassOddOpen p)

include hp in
theorem gaussianWeierstrassPullback_injective (n : ℕ) : Function.Injective (pull (q p) n) := by
  obtain ⟨D,Y,_,_,_,u,v,_,_,_,hu,hv,_⟩ := exists_gaussianMarkedResolvedComparison p hp
  let : IsOpenImmersion u.left := hu
  let : IsOpenImmersion v.left := hv
  let : StronglyLocallyContractibleSpace D.analyticSpace :=
    ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace D.analyticModel D.analyticSpace
  let : StronglyLocallyContractibleSpace Y.analyticSpace :=
    ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace Y.analyticModel Y.analyticSpace
  let hU := schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion u
  let hV := schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion v
  let : MetrizableSpace (S p) := hU.isEmbedding.metrizableSpace
  let : MetrizableSpace (W p) := hV.isEmbedding.metrizableSpace
  let : StronglyLocallyContractibleSpace (S p) := hU.stronglyLocallyContractibleSpace
  let : StronglyLocallyContractibleSpace (W p) := hV.stronglyLocallyContractibleSpace
  let : LocallyPathConnectedSpace (S p) := inferInstance
  let : LocallyPathConnectedSpace (W p) := inferInstance
  let : T2Space (S p) := inferInstance
  apply singular_pullback_injective_of_trace (q p)
    (gaussianWeierstrassTopMap_proper p).isClosedMap (gaussianWeierstrassTopMap_finiteFibres p)
    (gaussianSheafTrace p) 1536 (by decide) _ n
  rw [← gaussianSheafUnit_eq_lcRestriction]
  exact gaussianSheafUnit_trace p

include hp in
theorem gaussianWeierstrass_odd_of_orderedPullback_odd (n : ℕ) (a : H (W p) n)
    (h : pull (gaussianOrderedSign p) n (pull (q p) n a) = -pull (q p) n a) :
    pull (sign p) n a = -a := by
  have he : q p ≫ sign p = gaussianOrderedSign p ≫ q p := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    exact gaussianWeierstrassOddOpen_equivariant p
  apply gaussianWeierstrassPullback_injective p hp n
  change pull (q p) n (pull (sign p) n a) = (pull (q p) n).hom (-a)
  rw [map_neg, pull_comp, he, ← pull_comp]
  exact h

#print axioms gaussianWeierstrassPullback_injective
#print axioms gaussianWeierstrass_odd_of_orderedPullback_odd

end
end MumfordUpstream.GaussianWeierstrassScheme
