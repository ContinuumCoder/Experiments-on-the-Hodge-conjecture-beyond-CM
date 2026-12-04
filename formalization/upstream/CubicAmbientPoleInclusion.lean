import MumfordUpstream.CubicAmbientPoleRealization
import MumfordUpstream.HolomorphicDimensionVanishing

/-! # The native two-term pole complex in the actual de Rham complex -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem ambientComplementPresheaf_six_isZero : IsZero (ambientComplementPresheafDeRham.X 6) := by
  rw [IsZero.iff_id_eq_zero]
  apply NatTrans.ext
  funext W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  change f = 0
  apply MumfordUpstream.HolomorphicDimensionVanishing.holomorphicForms_eq_zero_of_finrank_lt
  change Module.finrank ℂ AmbientModel < 6
  simp [AmbientModel]

theorem ambientComplementDeRham_six_isZero : IsZero (ambientComplementDeRhamOnAmbient.X 6) := by
  have h : IsZero (ambientComplementDeRhamOnAmbientNat.X 6) :=
    ambientSheafify.map_isZero ambientComplementPresheaf_six_isZero
  exact h.of_iso (extendXAt 6)

/-- Inclusion of the native pole complex into the actual holomorphic complex on the complement. -/
def ambientPoleComplexInclusion : ambientPoleComplex.obj ⟶ ambientComplementDeRhamOnAmbient :=
  ambientPoleToComplementDeRham ambientComplementDeRham_six_isZero

#print axioms ambientPoleComplexInclusion

end

end MumfordUpstream.CubicAmbientTopology
