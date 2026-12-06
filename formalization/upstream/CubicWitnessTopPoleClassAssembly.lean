import MumfordUpstream.CubicWitnessOriginalGlobalHolomorphic
import MumfordUpstream.CubicWitnessRelaxedFiniteAnalyticRealization
import MumfordUpstream.CubicGlobalAnalyticPoleConstraint
import MumfordUpstream.CubicNativeFilteredPoleReduction

/-! A holomorphic five-form with ordinary chartwise pole order two
and the fixed finite-chart normalization gives the global constrained
Betti representative used in the witness calculation. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open CubicAmbientTopology CubicProjectiveTopology CubicAmbientSeparation
open CategoryTheory TopologicalSpace Set
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

private abbrev U := witnessFiniteAnalyticOpen
private abbrev V (a : AmbientChartIndex) := chartPreimageOpen a ⊤

/-- The chart equalities give an actual element of the ordinary pole sheaf. -/
def witnessOrdinaryPoleOfChartExpressions (z : HolomorphicFormsOnAmbientComplementOpen ⊤ 5)
    (η : ∀ a, Holomorphic.DeRhamComplex.forms AmbientModel (V a) 5)
    (hη : ∀ a, ambientPoleChartPullback a 5 ⊤ (V a) le_rfl z = affinePoleOnOpen a 5 2 (V a) (η a)) :
    GloballyRepresentedPoleForms 5 2 ∅ := by
  refine ⟨z,fun a x hx => ⟨⟨V a,hx,le_rfl,⟨η a,?_⟩,hη a⟩⟩⟩
  exact fun _ h => h.elim

private theorem witnessPoleSingularSupport_closed : IsClosed (singularSupport : Set CompactAmbient) := by
  let : T2Space CompactAmbient := compactAmbient_t2Space
  exact ((show compactWitnessPoints.Finite from (Set.finite_singleton _).insert _).image witnessInclusion).isClosed

/-- The finite chart contains both conditions on the numerator. A compatible
ordinary global pole therefore defines the constrained global form. -/
def witnessConstrainedPoleOfFiniteRepresentative (z : GloballyRepresentedPoleForms 5 2 ∅)
    (w : ambientPoleFormsOnOpen 5 2 singularSupport U)
    (hw : holomorphicOpenRestriction (inf_le_inf_right ambientComplement (le_top : U ≤ ⊤)) 5 z.val = w.val) :
    WitnessGlobalDoublePoleForms :=
  globalConstrainedPoleOfRestriction (le_top : U ≤ ⊤) 5 2 singularSupport
    witnessPoleSingularSupport_closed singularSupport_subset_witnessFiniteAnalyticOpen z (hw.symm ▸ w.property)

/-- The section obtained by the finite local normalization has its class
in the actual analytic relative cohomology of the cubic pair. -/
def witnessGlobalDoublePoleClassOfFiniteRepresentative (z : GloballyRepresentedPoleForms 5 2 ∅)
    (w : ambientPoleFormsOnOpen 5 2 singularSupport U)
    (hw : holomorphicOpenRestriction (inf_le_inf_right ambientComplement (le_top : U ≤ ⊤)) 5 z.val = w.val) :
    WitnessRelativeBetti6 :=
  witnessGlobalDoublePoleClass (witnessConstrainedPoleOfFiniteRepresentative z w hw)

#print axioms witnessOrdinaryPoleOfChartExpressions
#print axioms witnessGlobalDoublePoleClassOfFiniteRepresentative

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
