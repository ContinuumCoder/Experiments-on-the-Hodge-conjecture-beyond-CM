import OAI.AlgebraicGeometry.Comparison.Betti.SchemeProductTopology
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.ProjectiveVarietyCompactness
import Mathlib.Topology.Maps.Proper.Basic

/-! A closed relative projective presentation gives properness on complex points. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open OAI.AlgebraicGeometry.Comparison.Betti.SchemeProductTopology
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private abbrev CS := Over complexBase

/-- An embedding in a fixed compact factor times the parameter space
makes the projection proper in the genuine scheme point topology. -/
theorem schemePointMap_proper_of_closedProduct {X Y B : CS} (f : X ⟶ B)
    [CompactSpace (schemeComplexPoints Y)] (j : X ⟶ productScheme Y B) [IsClosedImmersion j.left]
    (h : j ≫ productRight Y B = f) : IsProperMap (schemeComplexPoints.map f) := by
  let E := productPointsHomeomorph Y B
  have hL : IsProperMap (E ∘ schemeComplexPoints.map j) := E.isClosedEmbedding.isProperMap.comp
    (schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion j).isProperMap
  have hF : schemeComplexPoints.map f = Prod.snd ∘ E ∘ schemeComplexPoints.map j := by
    funext x
    change schemeComplexPoints.map f x = schemeComplexPoints.map (productRight Y B) (schemeComplexPoints.map j x)
    rw [← schemeComplexPoints.map_comp,h]
  rw [hF]
  exact isProperMap_snd_of_compactSpace.comp hL

#print axioms schemePointMap_proper_of_closedProduct

end
end MumfordUpstream
