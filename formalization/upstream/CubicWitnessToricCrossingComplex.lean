import MumfordUpstream.CubicWitnessToricCrossingResidue
import Mumford.CubicNativeResidueDifferential

/-! The actual local residue sequence on the cubic Newton modification
is exact term by term and commutes with the shifted de Rham differentials. -/

namespace MumfordUpstream.CubicAmbientTopology.LocalCrossingFrame

open Mumford.Cubic Mumford.Cubic.Toric

noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency true

variable {y : Fin 5 → ℂ} {P : ChartPolynomials} {E : Finset ↥(vanishingCoordinates y)}
  (c : LocalCrossingFrame y P E)

def boundaryDifferential (q : ℕ) :
    logNumeratorLattice (K := ℂ) q c.t →ₗ[ℂ] logNumeratorLattice (K := ℂ) (q+1) c.t := by
  classical
  letI : LinearOrder (BoundaryChartIndices y c.toLocalStrictFrame.n) := linearOrderOfSTO WellOrderingRel
  exact nativeLogDifferential c.toLocalStrictFrame.frame q c.t c.boundaryRegular

def crossingDifferential (q : ℕ) :
    logNumeratorLattice (K := ℂ) q (c.g*c.t) →ₗ[ℂ] logNumeratorLattice (K := ℂ) (q+1) (c.g*c.t) := by
  classical
  letI : LinearOrder (BoundaryChartIndices y c.toLocalStrictFrame.n) := linearOrderOfSTO WellOrderingRel
  exact nativeLogDifferential c.toLocalStrictFrame.frame q (c.g*c.t) (c.normalRegular.mul c.boundaryRegular)

def strictDifferential (q : ℕ) :
    (logNumeratorLattice (K := ℂ) q (algebraMap c.R c.S c.t)).restrictScalars ℂ →ₗ[ℂ]
      (logNumeratorLattice (K := ℂ) (q+1) (algebraMap c.R c.S c.t)).restrictScalars ℂ := by
  classical
  letI : LinearOrder (TangentVariables (Sum.inr none : BoundaryChartIndices y c.toLocalStrictFrame.n)) :=
    linearOrderOfSTO WellOrderingRel
  exact nativeLogDifferential c.tangentFrame q (algebraMap c.R c.S c.t) c.boundaryRegularOnStrict

theorem inclusion_differential (q : ℕ) (w : logNumeratorLattice (K := ℂ) (q+1) c.t) :
    c.crossingDifferential (q+1) (c.inclusion q w) =
      c.inclusion (q+1) (c.boundaryDifferential (q+1) w) := by
  classical
  letI : LinearOrder (BoundaryChartIndices y c.toLocalStrictFrame.n) := linearOrderOfSTO WellOrderingRel
  exact crossingRegularNumerator_differential c.toLocalStrictFrame.frame q c.g c.t
    c.normalRegular c.boundaryRegular c.normalRegularOnBoundary c.boundaryRegularOnStrict w

theorem residue_differential (q : ℕ) (w : logNumeratorLattice (K := ℂ) (q+1) (c.g*c.t)) :
    c.residue (q+1) (c.crossingDifferential (q+1) w) =
      -c.strictDifferential q (c.residue q w) := by
  classical
  letI : LinearOrder (BoundaryChartIndices y c.toLocalStrictFrame.n) := linearOrderOfSTO WellOrderingRel
  letI : LinearOrder (TangentVariables (Sum.inr none : BoundaryChartIndices y c.toLocalStrictFrame.n)) :=
    linearOrderOfSTO WellOrderingRel
  exact crossingLogResidue_differential c.toLocalStrictFrame.frame (Sum.inr none) q c.g c.t c.tangentFrame
    c.toLocalStrictFrame.normal c.normalRegular c.boundaryRegular c.normalRegularOnBoundary
    c.boundaryRegularOnStrict w

#print axioms inclusion_differential
#print axioms residue_differential

end
end MumfordUpstream.CubicAmbientTopology.LocalCrossingFrame
