import Mumford.CubicComplexWitness
import Mumford.CubicMovingPolynomialNormalForm
import MumfordUpstream.CubicAmbientSingularCoordinates

/-! The two singular points of the compact witness and their affine coordinates. -/

namespace MumfordUpstream.CubicProjectiveTopology

noncomputable section

def compactWitnessSingularPoint : Fin 2 → CompactWitness := ![compactWitnessPoint0, compactWitnessPoint1]

end

end MumfordUpstream.CubicProjectiveTopology

namespace MumfordUpstream.CubicAmbientTopology

open CubicProjectiveTopology
open Mumford.Cubic Mumford.CubicPlaneConfiguration

noncomputable section

/-- The two isolated singularities, as points of the ambient projective bundle. -/
def compactWitnessAmbientSingularPoint (i : Fin 2) : ambientTop := witnessInclusion (compactWitnessSingularPoint i)

theorem witnessCenter_eq (j : Fin 2) :
    actualFramedCenter (witnessRows ℂ) 8 j = if j = 0 then witnessPoint0Coordinates else witnessPoint1Coordinates := by
  have hRoot : framedSecondSectionRoot (witnessRows ℂ) 8 = -5 := by
    norm_num [framedSecondSectionRoot,coefficients,witnessRows,uCoefficients]
  fin_cases j <;> simp [actualFramedCenter,hRoot,secondSectionCoordinates,witnessPoint0Coordinates,witnessPoint1Coordinates]
  funext i
  fin_cases i <;> rfl

end

end MumfordUpstream.CubicAmbientTopology
