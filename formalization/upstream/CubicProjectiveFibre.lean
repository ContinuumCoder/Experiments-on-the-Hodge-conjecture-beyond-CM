import MumfordUpstream.CubicAmbientTopology
import OAI.AlgebraicTopology.IntegralHomology.ProjectiveClass

/-! # The projective fibre in the topological bundle calculation

The ambient charts use the projectivization of a complex vector space. The
integral homology theorem in the pinned library uses the Grassmannian of
complex lines. Their identification is a homeomorphism for the given
topologies, via the normalized projection onto the line spanned by a vector.
-/

namespace MumfordUpstream.CubicAmbientTopology

open OAI.Kaplansky OAI.Kaplansky.ComplexGrassmann
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open MumfordUpstream.CubicProjectiveTopology
open CategoryTheory Topology

noncomputable section

private def euclideanCoordinates : EuclideanSpace ℂ (Fin 5) ≃ₗ[ℂ] Fibre :=
  EuclideanSpace.equiv (Fin 5) ℂ

private def euclideanRepresentative (v : FibreNonzero) : {x : EuclideanSpace ℂ (Fin 5) // x ≠ 0} :=
  ⟨euclideanCoordinates.symm v.val, fun h =>
    v.property (euclideanCoordinates.symm.injective (h.trans (map_zero _).symm))⟩

private theorem continuous_euclideanRepresentative : Continuous euclideanRepresentative := by
  apply Continuous.subtype_mk
  exact euclideanCoordinates.symm.toContinuousLinearEquiv.continuous.comp continuous_subtype_val

private def projectiveLinesEquiv : ProjectiveFibre ≃ Grassmann 1 4 := by
  change ProjectiveFibre ≃ {H : Submodule ℂ Fibre // Module.finrank ℂ H = 1}
  exact Projectivization.equivSubmodule ℂ Fibre

private theorem projectiveLine_eq_projection (v : FibreNonzero) :
    projectiveLinesEquiv (Projectivization.mk' ℂ v) =
      projectionToGrassmann (k := 4) (nonzeroVectorProjection (euclideanRepresentative v).val
        (euclideanRepresentative v).property) := by
  apply Subtype.ext
  change (Projectivization.mk ℂ v.val v.property).submodule =
    (projectionLine (nonzeroVectorProjection _ _)).map euclideanCoordinates.toLinearMap
  rw [Projectivization.submodule_mk, nonzeroVectorProjection_line, Submodule.map_span, Set.image_singleton]
  change Submodule.span ℂ {v.val} = Submodule.span ℂ {euclideanCoordinates (euclideanCoordinates.symm v.val)}
  rw [LinearEquiv.apply_symm_apply]

/-- Identification with the projective space whose homology is computed in the library. -/
def projectiveFibreHomeomorph : ProjectiveFibre ≃ₜ Grassmann 1 4 := by
  apply Continuous.homeoOfEquivCompactToT2 (f := projectiveLinesEquiv)
  apply ProjectiveZeroLocus.isOpenQuotientMap_projectivization_mk'.isQuotientMap.continuous_iff.mpr
  have hc := (continuous_projectionToGrassmann (k := 4)).comp
    ((continuous_nonzeroVectorProjection (d := 5)).comp continuous_euclideanRepresentative)
  exact hc.congr (fun v => (projectiveLine_eq_projection v).symm)

#print axioms projectiveFibreHomeomorph

end

end MumfordUpstream.CubicAmbientTopology
