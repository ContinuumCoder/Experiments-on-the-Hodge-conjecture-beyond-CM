import MumfordUpstream.CubicAmbientAnalyticAtlas
import OAI.AlgebraicGeometry.Comparison.Betti.ManifoldHolomorphicModuleSheaf
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.SheafQuasiIso

/-! # Holomorphic de Rham complexes on the ambient witness and complement -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped ContDiff Manifold

noncomputable section

/-- The native holomorphic de Rham complex of the compact projective bundle. -/
def compactAmbientHolomorphicDeRham := Holomorphic.SheafComplex.sheafComplex AmbientModel CompactAmbient

/-- The native holomorphic de Rham complex of the actual cubic complement. -/
def ambientComplementHolomorphicDeRham := Holomorphic.SheafComplex.sheafComplex AmbientModel (↥ambientComplement)

theorem ambientComplementHolomorphicDeRham_to_smooth_quasiIso :
    QuasiIso (Holomorphic.SheafComplex.inclusionSheafMap AmbientModel (↥ambientComplement)) :=
  Holomorphic.SheafQuasiIso.inclusionSheafMap_quasiIso AmbientModel (↥ambientComplement)

/-- The degree `p` holomorphic forms as a module over the structure sheaf of the ambient space. -/
def compactAmbientHolomorphicForms (p : ℕ) :=
  ManifoldHolomorphicModuleSheaf.manifoldHolomorphicFormModuleSheaf AmbientModel CompactAmbient p

#print axioms ambientComplementHolomorphicDeRham_to_smooth_quasiIso
#print axioms compactAmbientHolomorphicForms

end

end MumfordUpstream.CubicAmbientTopology
