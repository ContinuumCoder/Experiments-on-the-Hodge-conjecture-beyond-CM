import MumfordUpstream.CubicWitnessTopPoleClassAssembly

/-! Restricting one global chart expression to the marked affine open
preserves its actual cochain as well as the two numerator conditions. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open CategoryTheory TopologicalSpace Set
open CubicAmbientTopology CubicProjectiveTopology
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

private abbrev a := finiteEChart
private abbrev U := witnessFiniteAnalyticOpen
private abbrev V := chartPreimageOpen a U
private abbrev W := chartPreimageOpen a ⊤
private theorem hVW : V ≤ W := fun _ _ => trivial

private theorem finitePoleOfNumerator_compatible (z : GloballyRepresentedPoleForms 5 2 ∅)
    (η : Holomorphic.DeRhamComplex.forms AmbientModel W 5)
    (hη : ambientPoleChartPullback a 5 ⊤ W le_rfl z.val = affinePoleOnOpen a 5 2 W η)
    (η' : vanishingFormsOnOpen 5 (ambientChartParametrization a ⁻¹' singularSupport) V)
    (hη' : η'.val = holomorphicOpenRestriction hVW 5 η) :
    holomorphicOpenRestriction (inf_le_inf_right ambientComplement (le_top : U ≤ ⊤)) 5 z.val =
      (localConstrainedPoleFromNumerator a U le_rfl 5 2 singularSupport η').val := by
  apply chartComplementPullback_injective a U le_rfl 5
  rw [ambientPoleChartPullback_restrict a 5 (le_top : U ≤ ⊤) hVW (le_refl W) (le_refl V),hη]
  change holomorphicOpenRestriction (inf_le_inf_right (affineComplement a) hVW) 5
    (affinePoleOnOpen a 5 2 W η) =
      ambientPoleChartPullback a 5 U V le_rfl (localPoleFromNumerator a U le_rfl 5 2 η'.val).val
  rw [localPoleFromNumerator_fraction,hη']
  exact affinePoleOnOpen_natural a 5 2 hVW η

def witnessConstrainedPoleOfFiniteChartNumerator (z : GloballyRepresentedPoleForms 5 2 ∅)
    (η : Holomorphic.DeRhamComplex.forms AmbientModel W 5)
    (hη : ambientPoleChartPullback a 5 ⊤ W le_rfl z.val = affinePoleOnOpen a 5 2 W η)
    (η' : vanishingFormsOnOpen 5 (ambientChartParametrization a ⁻¹' singularSupport) V)
    (hη' : η'.val = holomorphicOpenRestriction hVW 5 η) : WitnessGlobalDoublePoleForms :=
  witnessConstrainedPoleOfFiniteRepresentative z (localConstrainedPoleFromNumerator a U le_rfl 5 2 singularSupport η')
    (finitePoleOfNumerator_compatible z η hη η' hη')

theorem witnessConstrainedPoleOfFiniteChartNumerator_val (z : GloballyRepresentedPoleForms 5 2 ∅)
    (η : Holomorphic.DeRhamComplex.forms AmbientModel W 5)
    (hη : ambientPoleChartPullback a 5 ⊤ W le_rfl z.val = affinePoleOnOpen a 5 2 W η)
    (η' : vanishingFormsOnOpen 5 (ambientChartParametrization a ⁻¹' singularSupport) V)
    (hη' : η'.val = holomorphicOpenRestriction hVW 5 η) :
    (witnessConstrainedPoleOfFiniteChartNumerator z η hη η' hη').val = z.val := rfl

#print axioms witnessConstrainedPoleOfFiniteChartNumerator

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
