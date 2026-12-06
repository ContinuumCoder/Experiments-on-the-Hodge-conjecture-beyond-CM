import Mumford.CubicToricRelaxedPole
import Mumford.CubicToricCoefficientLineBundle
import Mumford.CubicToricBlowupProper
import MumfordUpstream.AffineFlatModuleCohomology
import MumfordUpstream.HigherDirectImageFaithfullyFlatLocal

/-! The simple-pole Newton coefficient calculation remains acyclic in
degree one on the common flat affine base change. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.Cubic.Toric
open MumfordUpstream.AffineFlatModuleCohomology MumfordUpstream.HigherDirectImageFaithfullyFlatLocal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {T Y : Scheme.{0}} [IsAffine T] {a : Y ⟶ witnessNewtonScheme} {b : Y ⟶ T}
  {g : T ⟶ ambientNewtonSpace} [Flat g]

theorem newtonSimplePole_flatCohomology_one_zero (H : IsPullback a b witnessNewtonToAmbient g) (k : Fin 5) :
    schemeHZero ((Scheme.Modules.pullback a).obj (simplePoleCoefficient k)) 1 := by
  let : IsAffine ambientNewtonSpace := by unfold ambientNewtonSpace; infer_instance
  let : QuasiCompact witnessNewtonToAmbient := inferInstance
  have h : IsCompact (Set.univ : Set witnessNewtonScheme) := by
    simpa using QuasiCompact.isCompact_preimage (f := witnessNewtonToAmbient)
      (Set.univ : Set ambientNewtonSpace) isOpen_univ isCompact_univ
  let : CompactSpace witnessNewtonScheme := ⟨h⟩
  let : (simplePoleCoefficient k).IsQuasicoherent := (coefficientLineBundle (simplePoleHeight k)).isQuasicoherent
  exact affineSchemeCohomology_isZero_after_flat H _ 1 (witnessToricSimplePoleCoefficient_H1_zero k)

#print axioms newtonSimplePole_flatCohomology_one_zero

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
